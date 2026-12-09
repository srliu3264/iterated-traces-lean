import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmStair
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmTypedT
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmCell

/-! # `XiCoreL_S1Transport.AsmFinal`: the staircase of G4's six bricks is the transport cell

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Assembly4.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmFinal`; no `sorry`; prefix `xcLS1_t`). The station's transport (the
station written as the explicit left-nested composite of its letters) is the left-nested `compNat` nest of the letters' transports
typed at the ten-strand letters (`AsmTyped.xcLS1_tT`, `AsmTypedT.xcLS1_tT_eq`), re-nested to the pasted right-nested nest of the staircase (`xcLS1_t_sp_renest6`), the conjugating associator
composites being the re-nesting bookkeeping cells (`xcLS1_t_assocL6_rebr`) — the reshaping **`xcLS1_tA_SP`** (by `erw`: the 0-cells of the
ten-strand letters, `(Obj.fill I (· .subst pair)).eval`, and of the sink, `(Obj.fill (A ⊗ A*) ·).eval`, agree only by unfolding). Then
**`xcLS1_tStair_eq_cell`** (`XiCoreL_S1UnitSide.Skel.xcLS1_u_skel_assemble` on `AsmStair.xcLS1_tStair_eq_skel` and
`AsmCell.xcLS1_tCell_eq_skel`, with the kappa identity `xcLS1_tA_kappa` and the fired identity `xcLS1_tA_rE`), the content of the frozen
`xcLS1_transport` (whose proof is `rw [xcLS1_t_lhs_eq, xcLS1_tStair_eq_cell]`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

theorem xcLS1_tLσ_br6 (d : TwoDualizableData A) : ((Word.comp (Word.comp (Word.comp (Word.comp (Word.comp (xcLS1_tL1σ d) (xcLS1_tL2σ d)) (xcLS1_tL3σ d)) (xcLS1_tL4σ d)) (xcLS1_tL5σ d)) (xcLS1_tL6σ d))).braids = ((Word.comp (xcLS1_tL1σ d) (Word.comp (xcLS1_tL2σ d) (Word.comp (xcLS1_tL3σ d) (Word.comp (xcLS1_tL4σ d) (Word.comp (xcLS1_tL5σ d) (xcLS1_tL6σ d))))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **The reshaping of the station**: the transport-and-erase square of the station (the left-nested composite of its letters) is the pasted
squares of the six letters between the re-nesting bookkeeping cells of the erased and of the ten-strand letters. -/
theorem xcLS1_tA_SP (d : TwoDualizableData A) :
    squarePaste (xcLS1_tT d) (xcLS1_tE d) =
      whiskerLeftIso _ (rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))) ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d))) ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d))) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))) (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))))))) (xcLS1_tLe_br6 d)) ≪≫
        squarePaste (xcLS1_t𝕋comp d) (xcLS1_t𝔼comp d) ≪≫
        whiskerRightIso (rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp (xcLS1_tL1σ d) (xcLS1_tL2σ d)) (xcLS1_tL3σ d)) (xcLS1_tL4σ d)) (xcLS1_tL5σ d)) (xcLS1_tL6σ d)) (Word.comp (xcLS1_tL1σ d) (Word.comp (xcLS1_tL2σ d) (Word.comp (xcLS1_tL3σ d) (Word.comp (xcLS1_tL4σ d) (Word.comp (xcLS1_tL5σ d) (xcLS1_tL6σ d)))))) (xcLS1_tLσ_br6 d)).symm _ := by
  rw [xcLS1_tT_eq, xcLS1_tE_eq]
  erw [xcLS1_t_sp_renest6,
    xcLS1_t_assocL6_rebr (xcLS1_tL1σ d) (xcLS1_tL2σ d) (xcLS1_tL3σ d) (xcLS1_tL4σ d) (xcLS1_tL5σ d) (xcLS1_tL6σ d) (xcLS1_tLσ_br6 d),
    xcLS1_t_assocL6_rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) (xcLS1_tLe_br6 d)]
  try rfl

/-- **The staircase of G4's six bricks is the transport cell.** -/
theorem xcLS1_tStair_eq_cell (d : TwoDualizableData A) (M N P : A ⟶ A) : xcLS1_tStair d M N P = xcLS1_tCell d := by
  rw [xcLS1_tStair_eq_skel, xcLS1_tCell_eq_skel]
  exact (xcLS1_u_skel_assemble' _ _ _ _ _ _ _ (rebr (xcLS1_tHWZσ d) (xcLS1_tHWZrσ d) (xcLS1_tHWZσ_br d))
    (rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp (xcLS1_tL1σ d) (xcLS1_tL2σ d)) (xcLS1_tL3σ d)) (xcLS1_tL4σ d)) (xcLS1_tL5σ d)) (xcLS1_tL6σ d))
      (Word.comp (xcLS1_tL1σ d) (Word.comp (xcLS1_tL2σ d) (Word.comp (xcLS1_tL3σ d) (Word.comp (xcLS1_tL4σ d) (Word.comp (xcLS1_tL5σ d) (xcLS1_tL6σ d)))))) (xcLS1_tLσ_br6 d))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (xcLS1_tA_kappa d) (xcLS1_tA_SP d) rfl (xcLS1_tA_rE d)).symm

end

end TwoDualizableData

end Cattrace
