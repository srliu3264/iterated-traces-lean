import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof8
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof9
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof10
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiExchangeTools

/-! # `XiCoreL_ReorderParts_AZProof11`: the head of region AZ in the normal form (G2 aed0, for `xL_reorderParts_AZ`) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option linter.unusedSimpArgs false in
/-- **The core side of the head in the normal form**: `xL_reorderIC` and the core's hexagon factor, as the hexagon after `G1`, the two
braid interchanges and the exchanged `B15` (`rebrConj_exchange_free`, `xL_rpAZp_r1'`, `icW'_natural_left_rebrConj` backwards, `xL_rpAZp_r3`). -/
theorem xL_rpAZp_rhs (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_iF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xL_rpAZp_iF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) =
      rebrConj (xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (trW (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀))) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_l1s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
        (rebrConj (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r3s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
          (rebrConj (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r3m X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_r3t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) ≪≫
            rebrConj (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)) (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r4s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_l4t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) := by
  rw [xL_rpAZp_r0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀]
  dsimp only [xL_rpAZp_iF1, xL_rpAZp_cF0]
  rw [rebrConj_exchange_free (pre := (xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (u := (xL_rpAZp_uL X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (u' := (xL_rpAZp_uLp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (η := (tlW X₁ (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))) (mid := (xL_rpAZp_mid X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
      (θ := icW' (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)) (post := (xL_rpAZp_ipost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_ipre1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_ipost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ rfl rfl _,
    xL_rpAZp_r1' X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, ← Iso.trans_assoc,
    ← icW'_natural_left_rebrConj (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (A := xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (M := (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (M' := xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (C := (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
      (xL_rpAZp_l1s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (braids_nat_tgt (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇)).symm _ _ _,
    Iso.trans_assoc, xL_rpAZp_r3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, Iso.trans_assoc]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The head of region AZ**: the slot's `B1 B13 B14 B15` (with the station change to `V1`) equal `xL_reorderIC` followed by the core's
hexagon factor — both sides in the normal form, the stations merged at the hom level. -/
theorem xL_rpAZp_head (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xL_rpAZp_sF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xL_rpAZp_sF2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xL_rpAZp_sF3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫
        rebr (xL_rpAZ_S4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_brS4V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))) =
      xL_rpAZp_iF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xL_rpAZp_iF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  rw [xL_rpAZp_f0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_rpAZp_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_rpAZp_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_rpAZp_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_rpAZp_rhs X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end

end TwoDualizableData

end Cattrace
