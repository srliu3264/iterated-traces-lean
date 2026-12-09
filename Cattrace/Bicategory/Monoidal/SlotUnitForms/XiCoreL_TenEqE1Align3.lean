import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE1_2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Assembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Align3`: the alignment of G4's atoms 5–6 of `tenStrandBraidCompatE1` with the generator's factors

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (a8b00's `gen_xl_align.py` method) for `XiCoreL_TenEqE1`. For each
factor k: `xL_tenEqE1_al_k : rebrConj x y (ctxIso preG ηG postG) h₁ h₂ = rebrConj x y (ctxIso preT ηT postT) …`, G4's atom in its own context (the segment
emitter's form, `XiCoreL_TenEqE1Assembly`) equals the generator's factor context (`xL_tenPiE1` at `X_i := Obj.atom Y_i`) between the same stations `x y`, by the
generic rewrites of `XiCoreL_AlignTools` (`xLal_tl_split₀…₄`: G4's one `tlW` of the prefix tensor against the generator's nested per-strand `tlW`s;
`xLal_ctx_icW'_rebr_blocks`/`_conj`/`_shift` for the interchanges) and `rebrConj_ctx'`. The braids facts are the named theorems `xL_tenEqE1_hp_k`,
`xL_tenEqE1_hq_k` (station bookkeeping), `xL_tenEqE1_bs_k`, `xL_tenEqE1_bt_k` (the whole source/target words), and for interchanges `xL_tenEqE1_hu_k`,
`xL_tenEqE1_hv_k`, `xL_tenEqE1_hL_k`, `xL_tenEqE1_hR_k`, `xL_tenEqE1_hsL_k`, `xL_tenEqE1_hsR_k`; all by `simp only`. -/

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
theorem xL_tenEqE1_hu_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₁) ((Obj.atom Y₂).tensor
    (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₁)) ((Obj.atom Y₂).tensor (Obj.atom Y₇)))).comp ((Word.whiskerL
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₁))) (Word.braid (Obj.atom Y₂) (Obj.atom Y₇))).comp ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₁)) ((Obj.atom Y₇).tensor (Obj.atom Y₂))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₁) ((Obj.atom Y₇).tensor
    (Obj.atom Y₂)))))))).braids = ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₂) (Obj.atom
    Y₇)))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hv_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))).comp (Word.assocInv ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp ((Word.whiskerR
    (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp ((Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).braids = ((((((Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp
    (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp ((Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hp_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = (((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₇))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hq_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₂))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉))
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom
    Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
    Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃)
    (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_bs_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp ((icTgt (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids =
    ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
    Y₂).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₇)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)))))
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))))) (((((Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom
    Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR
    (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp ((Word.assoc (Obj.atom Y₈) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom
    Y₂)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor
    (Obj.atom Y₂)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉))
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom
    Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
    Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃)
    (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_bt_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp ((icSrc (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids =
    ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
    Y₂).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₇)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))))) (((((Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp ((Word.assoc
    (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃)
    (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.braid (Obj.atom Y₂) (Obj.atom Y₇))))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₂))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉))
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom
    Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
    Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃)
    (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 5: G4's atom in the generator's context. -/
theorem xL_tenEqE1_al_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp ((icTgt (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids) (h₂
    : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp ((icSrc (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp
    (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = y.braids) : rebrConj x y (ctxIso (Word.comp (Word.comp (pe1343
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))) (Iso.symm (icW' (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) h₁ h₂ = rebrConj x y (ctxIso (((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv
    (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR
    (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp
    ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))) ((icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₂) (Obj.atom
    Y₇))))) (((((Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.assocInv (Obj.atom
    Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))).comp ((Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom
    Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).symm ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom
    Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc
    (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (h₁.trans (xL_tenEqE1_bs_5
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE1_bt_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_ctx_symm]
  rw [xLal_ctx_icW'_rebr_blocks (xL_tenEqE1_hu_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_hv_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [rebrConj_symm, ctxIso_symm]
  exact rebrConj_ctx' _ (((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom
      Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
      Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
      ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor
      (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
      Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
      Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom
      Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor
      (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor (Obj.atom Y₇)) ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv
      (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))))
      ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))) ((((((((((((Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor
      (Obj.atom Y₂))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
      (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR
      (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
      Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid
      (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
      (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom
      Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
      Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
      Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom
      Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp
      (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
      (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom
      Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom
      Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))) (xL_tenEqE1_hp_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_hq_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      _ _
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hu_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅)
    (Obj.atom Y₆) (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (((Obj.atom Y₅).tensor (Obj.atom Y₆)).tensor (Obj.atom Y₇)))).comp
    (Word.assocInv ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇))).comp ((Word.whiskerR (Word.braid ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇)).comp ((Word.assoc ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₁).tensor
    (Obj.atom Y₂)) (Obj.atom Y₇)).comp ((Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) (((Obj.atom Y₁).tensor (Obj.atom Y₂)).tensor (Obj.atom Y₇))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₇))))))))).braids = (((Word.whiskerL (Obj.atom Y₁)
    ((Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))).comp (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom
    Y₆)) (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇))).comp ((Word.whiskerR
    (((Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))).comp (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom
    Y₅).tensor (Obj.atom Y₆)))).comp (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)))) (Obj.atom Y₇)).comp ((Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₇)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hL_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅)
    (Obj.atom Y₆) (Obj.atom Y₇))).comp (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₁)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hR_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) (Obj.atom
    Y₇)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₇)))))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hsL_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    (Obj.atom Y₇))))).strands = (((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))).tensor (Obj.atom Y₇)).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hsR_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂)))).tensor
    (Obj.atom Y₇)).strands = ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇))))).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hv_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (Word.whiskerL (Obj.atom Y₇) (((Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.assocInv ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp
    ((Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp ((Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).braids = ((((((Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom
    Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))).comp ((Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hp_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.whiskerR ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₅) (Obj.atom Y₆) (Obj.atom Y₇))).comp (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₁)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))) (Obj.atom Y₇) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).braids = ((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_hq_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.assocInv ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom
    Y₂)))) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((Word.whiskerR
    ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom
    Y₇)))))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.comp (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).braids = ((((((((((((Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom
    Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom
    Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_bs_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp ((icTgt (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp
    (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids =
    (((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv
    (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (((Word.whiskerR (((Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom
    Y₆))).comp (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)))).comp (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂)))) (((((Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp ((Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈))
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom
    Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄)
    (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂)
    (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_bt_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp ((icSrc (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp
    (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids =
    (((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv
    (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (((Word.whiskerL ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom
    Y₆)))) (((((Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp
    ((Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (((Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))).comp (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom
    Y₅).tensor (Obj.atom Y₆)))).comp (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈))
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom
    Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄)
    (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂)
    (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 6: G4's atom in the generator's context. -/
theorem xL_tenEqE1_al_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp ((icTgt (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp
    (Word.comp (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids)
    (h₂ : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp
    ((icSrc (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = y.braids) : rebrConj x y (ctxIso (Word.comp (Word.comp (pe1343
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Iso.symm (icW' (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) h₁ h₂ = rebrConj x y (ctxIso ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv
    (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))) ((icW' (((Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))).comp (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)))).comp
    (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)))) (((((Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv
    (Obj.atom Y₄) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor
    (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄)
    (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp ((Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).symm ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom
    Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc
    (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (h₁.trans (xL_tenEqE1_bs_6
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE1_bt_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_ctx_symm]
  rw [xLal_ctx_icW'_rebr_blocks (xL_tenEqE1_hu_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) rfl]
  rw [xLal_ctx_icW'_conj ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))).comp
      (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇)))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom
      Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇))) (Word.whiskerR (((Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))).comp
      (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)))).comp (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor
      (Obj.atom Y₂)))) (Obj.atom Y₇)) ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) (Obj.atom Y₇)).comp (Word.whiskerL
      (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) (Obj.atom Y₇)).comp (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁)
      (Obj.atom Y₂) (Obj.atom Y₇)))))) (((Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp
      (Word.assocInv ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp ((Word.whiskerR (Word.braid ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp ((Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀))))))) (xL_tenEqE1_hL_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_hR_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_hsL_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀) (xL_tenEqE1_hsR_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [xLal_ctx_icW'_shift]
  rw [xLal_ctx_icW'_rebr_blocks rfl (xL_tenEqE1_hv_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [rebrConj_symm, ctxIso_symm]
  exact rebrConj_ctx' _ ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom
      Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
      Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
      ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₃).tensor
      (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆)
      ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
      ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom
      Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))
      ((((((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
      Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
      (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂)
      ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
      (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
      Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄)
      (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom
      Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₃).tensor ((Obj.atom
      Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
      (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp
      (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
      ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
      Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom
      Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
      Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
      (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
      (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))
      (xL_tenEqE1_hp_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_hq_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _

end

end TwoDualizableData

end Cattrace
