import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Align1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Align2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Align3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Align4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Assembly

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Aligned`: G4's `tenStrandBraidCompatE2` with every atom in the generator's context

G2 TenEq hand, 2026-10-30 (`gen_teneq.py`, a8b00's `gen_xl_assembly.py` method): `xL_tenEqE2_g4_aligned : tenStrandBraidCompatE2 Y₁ … Y₁₀ = gF₁ ≪≫ (gF₂ ≪≫ …)`
where `xL_tenEqE2_gF_k := rebrConj M_(k-1) M_k (ctxIso preT ηT postT) …` (G4's stations `M_k` of the segment chain `xL_tenEqE2_g_eq`, the generator's context
and atom of factor k at `X_i := Obj.atom Y_i`): the chain lemma, then the 7 alignment lemmas `xL_tenEqE2_al_k` (`XiCoreL_TenEqE2Align<j>`) at their positions. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

abbrev xL_tenEqE2_gF_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (tenWordAfterE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (ctxIso (((((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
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
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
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
    (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))) ((icW' (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)))) (((Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))).comp (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₃) (Obj.atom Y₄)))))))).symm (((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) ((xL_tenEqE2_g_h1_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans
    (xL_tenEqE2_bs_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE2_bt_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqE2_g_h2_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))

abbrev xL_tenEqE2_gF_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇)
    (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (ctxIso ((((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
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
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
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
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₁₀)))))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (tlW (Obj.atom Y₇) (tlW (Obj.atom Y₈) (tlW (Obj.atom Y₉) (tlW (Obj.atom Y₂)
    ((hexSVar₁W (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))).symm))))))) (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom
    Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) ((xL_tenEqE2_g_h1_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans
    (xL_tenEqE2_bs_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE2_bt_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqE2_g_h2_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))

abbrev xL_tenEqE2_gF_3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))
    (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (ctxIso (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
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
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₁₀)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₈) ((Obj.atom Y₂).tensor (Obj.atom Y₉))
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₉))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor (Obj.atom Y₉)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₉))))) ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor (Obj.atom Y₁₀)))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor (Obj.atom Y₉)))))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))) ((icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)))))))
    ((Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)).comp (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))).symm
    (((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₂)))))) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))))) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₂)))) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₂)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉)
    (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) ((xL_tenEqE2_g_h1_3 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqE2_bs_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE2_bt_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans
    (xL_tenEqE2_g_h2_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqE2_gF_4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2386 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇)
    (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (wR₁Tgt (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))) (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))
    (ctxIso ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv
    (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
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
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) (tlW
    (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (tlW (Obj.atom Y₇) (tlW (Obj.atom Y₈) (tlW (Obj.atom Y₂) ((hexRVar₁W ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))).symm)))))) (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom
    Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom
    Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) ((xL_tenEqE2_g_h1_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqE2_bs_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) ((xL_tenEqE2_bt_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqE2_g_h2_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqE2_gF_5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe2413 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (Word.comp (pe2500 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2511 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (ctxIso
    (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom
    Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
    ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂)
    ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom
    Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₈)))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor
    (Obj.atom Y₈))))) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))) ((icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)))))) (((Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))).comp (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))).comp
    (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).symm (((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂))))
    ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) ((Obj.atom
    Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom
    Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))
    ((xL_tenEqE2_g_h1_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqE2_bs_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE2_bt_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀).symm.trans (xL_tenEqE2_g_h2_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqE2_gF_6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2500 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe2490 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2415 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2510 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (Word.comp (pe2568 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2579 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2549 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (ctxIso ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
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
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆)))
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))) ((icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇))))) (((Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))).comp (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).symm (((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom
    Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom
    Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) ((xL_tenEqE2_g_h1_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqE2_bs_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) ((xL_tenEqE2_bt_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqE2_g_h2_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

abbrev xL_tenEqE2_gF_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) := rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2568 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe2560 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2578 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))) (Word.comp (pe2549 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (tenWordAfterE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (ctxIso (((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom
    Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
    ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))) ((icW' (((Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom
    Y₅).tensor (Obj.atom Y₆))).comp (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆)))).comp (Word.assoc (Obj.atom Y₅)
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)))) (((Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))).symm (((((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂)
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom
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
    Y₄)))))))))))) ((xL_tenEqE2_g_h1_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).trans (xL_tenEqE2_bs_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE2_bt_7 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans (xL_tenEqE2_g_h2_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))

theorem xL_tenEqE2_g4_aligned (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenStrandBraidCompatE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) =
      (xL_tenEqE2_gF_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) ≪≫
      ((xL_tenEqE2_gF_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) := by
  rw [xL_tenEqE2_g_eq]
  conv_lhs => enter [1]; rw [xL_tenEqE2_al_1]
  conv_lhs => enter [2, 1]; rw [xL_tenEqE2_al_2]
  conv_lhs => enter [2, 2, 1]; rw [xL_tenEqE2_al_3]
  conv_lhs => enter [2, 2, 2, 1]; rw [xL_tenEqE2_al_4]
  conv_lhs => enter [2, 2, 2, 2, 1]; rw [xL_tenEqE2_al_5]
  conv_lhs => enter [2, 2, 2, 2, 2, 1]; rw [xL_tenEqE2_al_6]
  conv_lhs => enter [2, 2, 2, 2, 2, 2]; rw [xL_tenEqE2_al_7]
  rfl

end

end TwoDualizableData

end Cattrace
