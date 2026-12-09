import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmStations
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmPasteGen

/-! # `XiCoreL_S1Transport.AsmStair`: the staircase of G4's six bricks is one letter skeleton

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Assembly2.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmStair`; no `sorry`; prefix `xcLS1_t`). The staircase `xcLS1_tStair`
(Tools) is the six letter skeletons pasted (`AsmStations.xcLS1_tLetk_skel`, `AsmPasteGen.xcLS1_t_skel_paste6`): one skeleton on the
right-nested station `xcLS1_tHWZr` with the composed G4 letters `xcLS1_tGcomp`, the composed ten-strand letters `xcLS1_tLσcomp`, the
pasted pair-grouping `rebr`s `xcLS1_tR`, the right-nested `compNat` nests of the transports `xcLS1_t𝕋comp` and of the unit removals
`xcLS1_t𝔼comp`, the composed fired letters `xcLS1_tFcomp` and the composed fired `rebr`s `xcLS1_tRE` (**`xcLS1_tStair_eq_skel`**). The
pasted bookkeeping cells fold into single `rebr`s (`xcLS1_tR_eq`, `xcLS1_tRE_eq`), which gives the kappa identity of the assembly
(**`xcLS1_tA_kappa`**: the cell's pair-grouping `rebr` followed by the re-nesting `rebr` is `xcLS1_tR`) and its fired identity
(**`xcLS1_tA_rE`**: the re-nesting `rebr` of the erased letters followed by `xcLS1_tRE` is the cell's fired `rebr`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The pasted pieces, as `xcLS1_t_skel_paste` produces them -/

/-- G4's six letters composed (`= (xcLS1_tW39 d).eval`). -/
abbrev xcLS1_tGcomp (d : TwoDualizableData A) :=
  (xcLS1_tG1 d).eval ≫ ((xcLS1_tG2 d).eval ≫ ((xcLS1_tG3 d).eval ≫ ((xcLS1_tG4 d).eval ≫ ((xcLS1_tG5 d).eval ≫ (xcLS1_tG6 d).eval))))
/-- The six ten-strand letters composed (`= (xcLS1_tHWZrσ d).eval`). -/
abbrev xcLS1_tLσcomp (d : TwoDualizableData A) :=
  (xcLS1_tL1σ d).eval ≫ ((xcLS1_tL2σ d).eval ≫ ((xcLS1_tL3σ d).eval ≫ ((xcLS1_tL4σ d).eval ≫ ((xcLS1_tL5σ d).eval ≫ (xcLS1_tL6σ d).eval))))
/-- G4's six fired letters composed (`= (xcLS1_tW45 d).eval`). -/
abbrev xcLS1_tFcomp (d : TwoDualizableData A) :=
  (xcLS1_tF1 d).eval ≫ ((xcLS1_tF2 d).eval ≫ ((xcLS1_tF3 d).eval ≫ ((xcLS1_tF4 d).eval ≫ ((xcLS1_tF5 d).eval ≫ (xcLS1_tF6 d).eval))))
/-- The six transports composed (`= Word.transport d.coevDual (xcLS1_tHWZr d)`). -/
abbrev xcLS1_t𝕋comp (d : TwoDualizableData A) :=
  compNat (xcLS1_tT1 d) (compNat (xcLS1_tT2 d) (compNat (xcLS1_tT3 d) (compNat (xcLS1_tT4 d) (compNat (xcLS1_tT5 d) (xcLS1_tT6 d)))))
/-- The six unit removals composed (`= Word.eraseNat (xcLS1_tHWZr d) _ _`). -/
abbrev xcLS1_t𝔼comp (d : TwoDualizableData A) :=
  compNat (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (compNat (Word.eraseNat (xcLS1_tL2 d) (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (compNat (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (compNat (Word.eraseNat (xcLS1_tL4 d) (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (compNat (Word.eraseNat (xcLS1_tL5 d) (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) (Word.eraseNat (xcLS1_tL6 d) (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))))))

theorem xcLS1_tW39_eval (d : TwoDualizableData A) : (xcLS1_tW39 d).eval = xcLS1_tGcomp d := rfl
theorem xcLS1_tW45_eval (d : TwoDualizableData A) : (xcLS1_tW45 d).eval = xcLS1_tFcomp d := rfl
theorem xcLS1_tHWZrσ_eval (d : TwoDualizableData A) : (xcLS1_tHWZrσ d).eval = xcLS1_tLσcomp d := rfl

/-! ### The staircase as one skeleton -/

set_option maxHeartbeats 1000000 in
/-- **The staircase is one skeleton**: the six letter skeletons pasted (`xcLS1_t_skel_paste6`). -/
theorem xcLS1_tStair_eq_skel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xcLS1_tStair d M N P =
      xcLS1_tlift_skel (xcLS1_tGcomp d) (xcLS1_tAIn6w d).eval (xcLS1_tS6 d) (Iso.refl _) (xcLS1_tAIn0w d).eval (xcLS1_tLσcomp d) (xcLS1_tR d)
        _ _ (xcLS1_tσ6 d) _ _ _ _ (xcLS1_t𝕋comp d) (xcLS1_t𝔼comp d) (xcLS1_tS0 d) (xcLS1_tσ0 d) (xcLS1_tFcomp d) (xcLS1_tRE d) (xcLS1_tM0 d) := by
  change squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (g1eBSinkZAcross1 d M N P)))
    (squarePaste (tlComp₂₂ A (g1eBSinkWAcross1 d M N P))
      (squarePaste (tlComp₂₂ A (g1eBSinkZAcross2 d M N P))
        (squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (xcLS1_tE5 d))))
          (squarePaste (g1eBSinkWAcross4 d M N P) (sinkBottomPast d.coevDual (xcLS1_tE7 d)))))) = _
  simp only [xcLS1_tLet1_skel, xcLS1_tLet2_skel, xcLS1_tLet3_skel, xcLS1_tLet4_skel, xcLS1_tLet5_skel, xcLS1_tLet6_skel]
  exact xcLS1_t_skel_paste6


/-! ### The pasted bookkeeping cells as single `rebr`s -/

theorem xcLS1_tR_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)).braids = (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZrσ d)).braids :=
  (xcLS1_tBr39 d).trans (xcLS1_tHWZσ_br' d)

/-- The pasted pair-grouping `rebr`s of the six letters are the pair-grouping `rebr` of the right-nested station. -/
theorem xcLS1_tR_eq (d : TwoDualizableData A) :
    xcLS1_tR d = rebr (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZrσ d)) (xcLS1_tR_br d) := by
  unfold xcLS1_tR
  erw [xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr]
  rfl

/-- **The kappa identity of the assembly**: the cell's pair-grouping `rebr` followed by the re-nesting `rebr` is the pasted bookkeeping. -/
theorem xcLS1_tA_kappa (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)) (xcLS1_tBr39 d) ≪≫
      whiskerLeftIso (xcLS1_tAIn d).eval (rebr (xcLS1_tHWZσ d) (xcLS1_tHWZrσ d) (xcLS1_tHWZσ_br d)) = xcLS1_tR d := by
  rw [xcLS1_tR_eq]
  erw [← rebr_compL (xcLS1_tAIn d) _ _ (xcLS1_tHWZσ_br d) (xcLS1_tHWZσ_br' d), rebr_trans]
  rfl

theorem xcLS1_tRE_br (d : TwoDualizableData A) : ((Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)))))))).braids = (xcLS1_tW45 d).braids :=
  xcLS1_t_br_wrwl (xcLS1_tLet1_brE d) (xcLS1_t_br_wrwl (xcLS1_tLet2_brE d) (xcLS1_t_br_wrwl (xcLS1_tLet3_brE d)
    (xcLS1_t_br_wrwl (xcLS1_tLet4_brE d) (xcLS1_t_br_wrwl (xcLS1_tLet5_brE d) (xcLS1_tLet6_brE d)))))

/-- The composed fired `rebr`s of the six letters are the fired `rebr` of the right-nested composite of the erased letters. -/
theorem xcLS1_tRE_eq (d : TwoDualizableData A) : xcLS1_tRE d = rebr (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))))))) (xcLS1_tW45 d) (xcLS1_tRE_br d) := by
  unfold xcLS1_tRE
  erw [xcLS1_t_rebr_wrwl', xcLS1_t_rebr_wrwl', xcLS1_t_rebr_wrwl', xcLS1_t_rebr_wrwl', xcLS1_t_rebr_wrwl']
  rfl

theorem xcLS1_tLe_br6 (d : TwoDualizableData A) : ((Word.comp (Word.comp (Word.comp (Word.comp (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))) ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d))) ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d))) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)))).braids = ((Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **The fired bookkeeping of the assembly**: the re-nesting `rebr` of the erased letters followed by the pasted fired `rebr`s is the cell's
fired `rebr` (the erased station `xcLS1_feHWZe` is the left-nested composite of the erased letters). -/
theorem xcLS1_tA_rE (d : TwoDualizableData A) :
    rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))) ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d))) ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d))) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))) (Word.comp ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))))))) (xcLS1_tLe_br6 d) ≪≫ xcLS1_tRE d = rebr (xcLS1_feHWZe d) (xcLS1_tW45 d) (xcLS1_tBr45 d) := by
  rw [xcLS1_tRE_eq]
  erw [rebr_trans]
  rfl

end

end TwoDualizableData

end Cattrace
