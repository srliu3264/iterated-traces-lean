import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Defs2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids5
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids6

/-!
# The left core `XiCoreL_AZ`: the two ends of the chain derivation

`xcLAZ_s0` : the tensor chain `xcLAZ_ten` is the derivation's first station chain; `xcLAZ_sfin` : the last station chain is the slot
chain `xcLAZ_slot` (both by passing to the hom chains and unfolding the stations).
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
theorem xcLAZ_s0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : xcLAZ_ten X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ =
    rebrConj (xcLAZ_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁ (tlW
      X₂ (trW (ybW X₃ X₄ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br0 X₁ X₂ X₃ X₄ X₅ X₆
      X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (trW (hexRVar₁W X₃ (X₅.tensor (X₆.tensor X₇)) X₄) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br1 X₁ X₂ X₃ X₄
      X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₃ X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR
      X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).symm (xcLAZ_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (trW (hexSVar₁W (X₅.tensor (X₆.tensor X₇)) X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))) (xcLAZ_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br3 X₁ X₂ X₃
      X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (tlW X₅ (tlW X₆ (tlW X₇ (trW (nuW X₃ X₄) (X₉.tensor (X₈.tensor X₁₀)))))))) (xcLAZ_wd14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br4 X₁ X₂ X₃ X₄ X₅
      X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_br5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  ext
  simp only [xcLAZ_slot, xcLAZ_ten, xcLAZ_W0, xcLAZ_W1, xcLAZ_W2, xcLAZ_W3, xcLAZ_W4, xcLAZ_Wend, xcLAZ_V1, xcLAZ_V2, xcLAZ_V3, xcLAZ_V4, xcLAZ_V5, xcLAZ_V6, xcLAZ_wd0, xcLAZ_wd1, xcLAZ_wd2, xcLAZ_wd3, xcLAZ_wd4, xcLAZ_wd5, xcLAZ_wd6, xcLAZ_wd7, xcLAZ_wd8, xcLAZ_wd9, xcLAZ_wd10, xcLAZ_wd11, xcLAZ_wd12, xcLAZ_wd13, xcLAZ_wd14, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  all_goals rfl

set_option maxHeartbeats 40000000 in
theorem xcLAZ_sfin (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    rebrConj (xcLAZ_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd114 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br76 X₁ X₂ X₃
      X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd115 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd116 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W (X₅.tensor (X₆.tensor X₇)) X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))) (xcLAZ_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br77 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd115 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd117 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd118 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))) (xcLAZ_wd119 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd117 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd120 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd121 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd122 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br79
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd120 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd123 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd121 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd124 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br81 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd123 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd125 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd126 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd124 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br82 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd125 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd127 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (nuW X₃ X₄) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))) (xcLAZ_wd128 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br83 X₁
      X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_br84 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) = xcLAZ_slot X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  ext
  simp only [xcLAZ_slot, xcLAZ_ten, xcLAZ_W0, xcLAZ_W1, xcLAZ_W2, xcLAZ_W3, xcLAZ_W4, xcLAZ_Wend, xcLAZ_V1, xcLAZ_V2, xcLAZ_V3, xcLAZ_V4, xcLAZ_V5, xcLAZ_V6, xcLAZ_wd2, xcLAZ_wd11, xcLAZ_wd15, xcLAZ_wd43, xcLAZ_wd113, xcLAZ_wd114, xcLAZ_wd115, xcLAZ_wd116, xcLAZ_wd117, xcLAZ_wd118, xcLAZ_wd119, xcLAZ_wd120, xcLAZ_wd121, xcLAZ_wd122, xcLAZ_wd123, xcLAZ_wd124, xcLAZ_wd125, xcLAZ_wd126, xcLAZ_wd127, xcLAZ_wd128, icW'_symm, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  all_goals rfl

end TwoDualizableData
end Cattrace
