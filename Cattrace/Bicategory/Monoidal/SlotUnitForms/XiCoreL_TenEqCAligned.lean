import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAlign1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAlign2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAssembly

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAligned`: G4's `tenStrandBraidCompatC` with every atom in the generator's context

G2 TenEq hand, 2026-10-30 (`gen_teneq.py`, a8b00's `gen_xl_assembly.py` method): `xL_tenEqC_g4_aligned : tenStrandBraidCompatC Y₁ … Y₁₀ = gF₁ ≪≫ (gF₂ ≪≫ …)`
where `xL_tenEqC_gF_k := rebrConj M_(k-1) M_k (ctxIso preT ηT postT) …` (G4's stations `M_k` of the segment chain `xL_tenEqC_g_eq`, the generator's context and
atom of factor k at `X_i := Obj.atom Y_i`): the chain lemma, then the 4 alignment lemmas `xL_tenEqC_al_k` (`XiCoreL_TenEqCAlign<j>`) at their positions. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

abbrev xL_tenEqC_gF_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (tenWordAfterB Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (Word.comp (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc264 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (ctxIso
    ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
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
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (trW (hexSVar₁W (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))) ((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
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
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))) ((xL_tenEqC_g_h1_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqC_bs_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    ((xL_tenEqC_bt_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqC_g_h2_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqC_gF_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc279
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc292 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) (ctxIso
    (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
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
    Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))) ((icW' (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₇) (Obj.atom Y₉))))) ((Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))).symm (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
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
    Y₄))))))))))))) ((xL_tenEqC_g_h1_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqC_bs_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqC_bt_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqC_g_h2_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqC_gF_3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pc292 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc50 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor
    (Obj.atom Y₅) (Obj.atom Y₆)) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₉)) (Obj.atom Y₇)) (Obj.tensor (Obj.atom Y₂) (Obj.tensor
    (Obj.atom Y₃) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₁₀) (Obj.atom Y₄))))))) (pc56 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pc83 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc100 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pc322 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc319 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) (ctxIso (((((((((((((Word.whiskerL (Obj.atom Y₁)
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
    Y₁₀)))))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₇) (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (trW (hexSVar₁W (Obj.atom
    Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))
    ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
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
    Y₄))))))))))))) ((xL_tenEqC_g_h1_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqC_bs_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqC_bt_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqC_g_h2_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqC_gF_4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.comp (pc284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom
    Y₁))) (Word.whiskerR (Word.comp (Word.braid (Obj.atom Y₇) (Obj.atom Y₉)) (Word.braid (Obj.atom Y₉) (Obj.atom Y₇))) (Obj.tensor (Obj.atom Y₂) (Obj.tensor
    (Obj.atom Y₃) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₁₀) (Obj.atom Y₄))))))) (pc308 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pc319 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀))))))))) (tenWordAfterC Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (ctxIso ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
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
    Y₁₀)))))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (trW (nuW (Obj.atom Y₇) (Obj.atom Y₉))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))) ((((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₇) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom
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
    Y₄))))))))))))) ((xL_tenEqC_g_h1_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqC_bs_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqC_bt_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqC_g_h2_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

theorem xL_tenEqC_g4_aligned (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenStrandBraidCompatC Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) =
      (xL_tenEqC_gF_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqC_gF_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqC_gF_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqC_gF_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) := by
  rw [xL_tenEqC_g_eq]
  conv_lhs => enter [1]; rw [xL_tenEqC_al_1]
  conv_lhs => enter [2, 1]; rw [xL_tenEqC_al_2]
  conv_lhs => enter [2, 2, 1]; rw [xL_tenEqC_al_3]
  conv_lhs => enter [2, 2, 2]; rw [xL_tenEqC_al_4]
  rfl

end

end TwoDualizableData

end Cattrace
