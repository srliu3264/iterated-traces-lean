import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# The left core `XiCoreL_AZ`: the helpers of `xcLAZ_core` (prefix `xcLAZ_`)

Support for the stage lemmas of `xcLAZ_core` (`XiCoreL_AZ/Stage*`): the named braid bookkeeping of the kill `ν(3,4)` at the
interchange with `⟦8▷9⟧` (`xcLAZ_g1kill_*`, the `k₁` of `l2a_ic_kill`) and of the
`nu_braidNat_rebrConj` stations (`xcLAZ_nu_k₁'`, `xcLAZ_nu_k₂'`): a `by simp` proof inside a transported term carries the normalized
statement as its type and blocks `rw`. The generic kill bridges and the whisker-nest law are `XiKillTools`.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The kill `ν(3,4)` under `1 2 5 6 7`: its source word has the braids of `⟦3▷4⟧ ⟦4▷3⟧`. -/
theorem xcLAZ_g1kill_h₁ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₃ X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃))))))).braids = ((Word.id (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ ((Word.braid X₃ X₄).comp (Word.braid X₄ X₃))))))).comp (Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
/-- The kill's target word is braid-free. -/
theorem xcLAZ_g1kill_h₂ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))))))).comp (Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄))))))))).braids = (Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end TwoDualizableData
end Cattrace
