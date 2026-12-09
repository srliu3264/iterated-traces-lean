import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter3_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter4_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6_stmt

/-! # `XiCoreL_S1Transport.AsmStations`: the station read right-nested, and the six letters as skeletons

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Assembly.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmStations`; no `sorry`; prefix `xcLS1_t`). Step (iii) of the assembly
of (T): the station `xcLS1_HWZ` read right-nested (`xcLS1_tHWZr`, the nesting the pasted staircase produces) with its braid facts against
the left-nested station; the six letters' transports typed at the ten-strand letters (`xcLS1_tT1 … tT6`, the `fill` boundary paid once per
letter); the six letter statements `xcLS1_tLet1 … tLet6` (Letter1_stmt … Letter6_stmt, proved) read as letter skeletons
`xcLS1_tlift_skel` (Lift), by `rfl` after the rewrite; and the pasted bookkeeping of the six letters as `xcLS1_t_skel_paste` produces it:
the pair-grouping `rebr`s pasted (`xcLS1_tR`) and the fired `rebr`s composed (`xcLS1_tRE`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Rebr

variable [SymmetricMonoidalBicategory B]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Re-nesting six composed words does not change the braids after substitution and filling (the braids of a composite concatenate). -/
theorem xcLS1_t_assoc6_subst_br {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂) (f₃ : Word s₂ s₃)
    (f₄ : Word s₃ s₄) (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) (σ : Obj (Option B)) (X : B) :
    (Word.fill X (Word.subst (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆) σ)).braids =
      (Word.fill X (Word.subst (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))) σ)).braids := by
  simp only [Word.subst, Word.fill, Word.braids, Word.braidsAux, List.append_assoc]

end Rebr

section Station

variable [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The station read right-nested, and its braid facts against `xcLS1_HWZ` -/

/-- The station `xcLS1_HWZ` with its six letters composed right-nested (the nesting the pasted staircase produces). -/
abbrev xcLS1_tHWZr (d : TwoDualizableData A) :=
  Word.comp (xcLS1_tL1 d) (Word.comp (xcLS1_tL2 d) (Word.comp (xcLS1_tL3 d) (Word.comp (xcLS1_tL4 d) (Word.comp (xcLS1_tL5 d) (xcLS1_tL6 d)))))

theorem xcLS1_tHWZr_proper (d : TwoDualizableData A) : (xcLS1_tHWZr d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tHWZr_holes (d : TwoDualizableData A) : (xcLS1_tHWZr d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The right-nested station with the pair substituted for the hole. -/
abbrev xcLS1_tHWZrσ (d : TwoDualizableData A) := ((xcLS1_tHWZr d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tHWZ_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_HWZ d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tHWZr d)).braids := by
  rw [xcLS1_tHWZ_eq]
  simp only [Word.fill, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tHWZ_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_HWZ d)).braids = (Word.fill (unitObj B) (xcLS1_tHWZr d)).braids := by
  rw [xcLS1_tHWZ_eq]
  simp only [Word.fill, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tHWZ_br_erase (d : TwoDualizableData A) :
    ((xcLS1_HWZ d).erase (xcLS1_feHWZp d) (xcLS1_feHWZh d)).braids =
      ((xcLS1_tHWZr d).erase (xcLS1_tHWZr_proper d) (xcLS1_tHWZr_holes d)).braids := by
  show (Word.erase ((((((xcLS1_tL1 d).comp (xcLS1_tL2 d)).comp (xcLS1_tL3 d)).comp (xcLS1_tL4 d)).comp (xcLS1_tL5 d)).comp (xcLS1_tL6 d))
    (xcLS1_feHWZp d) (xcLS1_feHWZh d)).braids = _
  simp only [Word.erase, Word.braids, Word.braidsAux, List.append_assoc]

theorem xcLS1_tHWZσ_br (d : TwoDualizableData A) : (xcLS1_tHWZσ d).braids = (xcLS1_tHWZrσ d).braids :=
  xcLS1_t_assoc6_subst_br (xcLS1_tL1 d) (xcLS1_tL2 d) (xcLS1_tL3 d) (xcLS1_tL4 d) (xcLS1_tL5 d) (xcLS1_tL6 d) (xcLS1_tPair d) (unitObj B)

theorem xcLS1_tHWZσ_br' (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)).braids = (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZrσ d)).braids := by
  simp only [Word.braids, Word.braidsAux]
  exact congrArg _ (xcLS1_tHWZσ_br d)

/-! ### The transports of the letters, typed at the ten-strand letters (the `fill` boundary paid once per letter) -/

/-- The transport of letter 1, typed with the ten-strand letter `xcLS1_tL1σ` on its lower side. -/
abbrev xcLS1_tT1 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL1 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL1 d)).eval ≅
      (xcLS1_tL1σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL1 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL1 d)

/-- The transport of letter 2, typed with the ten-strand letter `xcLS1_tL2σ` on its lower side. -/
abbrev xcLS1_tT2 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL2 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL2 d)).eval ≅
      (xcLS1_tL2σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL2 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL2 d)

/-- The transport of letter 3, typed with the ten-strand letter `xcLS1_tL3σ` on its lower side. -/
abbrev xcLS1_tT3 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL3 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL3 d)).eval ≅
      (xcLS1_tL3σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL3 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL3 d)

/-- The transport of letter 4, typed with the ten-strand letter `xcLS1_tL4σ` on its lower side. -/
abbrev xcLS1_tT4 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL4 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL4 d)).eval ≅
      (xcLS1_tL4σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL4 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL4 d)

/-- The transport of letter 5, typed with the ten-strand letter `xcLS1_tL5σ` on its lower side. -/
abbrev xcLS1_tT5 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL5 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL5 d)).eval ≅
      (xcLS1_tL5σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL5 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL5 d)

/-- The transport of letter 6, typed with the ten-strand letter `xcLS1_tL6σ` on its lower side. -/
abbrev xcLS1_tT6 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL6 d).src ≫ (Word.fill (unitObj B) (xcLS1_tL6 d)).eval ≅
      (xcLS1_tL6σ d).eval ≫ Obj.hom d.coevDual (xcLS1_tL6 d).tgt :=
  Word.transport d.coevDual (xcLS1_tL6 d)

/-! ### The six letters as skeletons -/

/-- Letter 1 as a skeleton. -/
theorem xcLS1_tLet1_skel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (tlComp₂₂ d.dual (g1eBSinkZAcross1 d M N P)) =
    xcLS1_tlift_skel _ _ _ (xcLS1_tM1 d) _ _
      (rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)) (xcLS1_tLet1_br d)) _ _
      (xcLS1_tσ1 d) _ _ _ _ (xcLS1_tT1 d)
      (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) _ (xcLS1_tσ0 d) _
      (rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (xcLS1_tF1 d) (xcLS1_tLet1_brE d)) (xcLS1_tM0 d) := by
  rw [xcLS1_tLet1]
  rfl

/-- Letter 2 as a skeleton. -/
theorem xcLS1_tLet2_skel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (g1eBSinkWAcross1 d M N P) =
    xcLS1_tlift_skel _ _ _ (xcLS1_tM2 d) _ _
      (rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d)) (xcLS1_tLet2_br d)) _ _
      (xcLS1_tσ2 d) _ _ _ _ (xcLS1_tT2 d)
      (Word.eraseNat (xcLS1_tL2 d) (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) _ (xcLS1_tσ1 d) _
      (rebr ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (xcLS1_tF2 d) (xcLS1_tLet2_brE d)) (xcLS1_tM1 d) := by
  rw [xcLS1_tLet2]
  rfl

/-- Letter 3 as a skeleton. -/
theorem xcLS1_tLet3_skel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (g1eBSinkZAcross2 d M N P) =
    xcLS1_tlift_skel _ _ _ (xcLS1_tM3 d) _ _
      (rebr (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)) (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)) (xcLS1_tLet3_br d)) _ _
      (xcLS1_tσ3 d) _ _ _ _ (xcLS1_tT3 d)
      (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) _ (xcLS1_tσ2 d) _
      (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (xcLS1_tF3 d) (xcLS1_tLet3_brE d)) (xcLS1_tM2 d) := by
  rw [xcLS1_tLet3]
  rfl

/-- Letter 4 as a skeleton. -/
theorem xcLS1_tLet4_skel (d : TwoDualizableData A) :
    tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (xcLS1_tE5 d))) =
    xcLS1_tlift_skel _ _ _ (xcLS1_tM4 d) _ _
      (rebr (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)) (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)) (xcLS1_tLet4_br d)) _ _
      (xcLS1_tσ4 d) _ _ _ _ (xcLS1_tT4 d)
      (Word.eraseNat (xcLS1_tL4 d) (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) _ (xcLS1_tσ3 d) _
      (rebr ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (xcLS1_tF4 d) (xcLS1_tLet4_brE d)) (xcLS1_tM3 d) := by
  rw [xcLS1_tLet4]
  rfl

/-- Letter 5 as a skeleton. -/
theorem xcLS1_tLet5_skel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSinkWAcross4 d M N P =
    xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _
      (rebr (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d)) (xcLS1_tLet5_br d)) _ _
      (xcLS1_tσ5 d) _ _ _ _ (xcLS1_tT5 d)
      (Word.eraseNat (xcLS1_tL5 d) (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) _ (xcLS1_tσ4 d) _
      (rebr ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) (xcLS1_tF5 d) (xcLS1_tLet5_brE d)) (xcLS1_tM4 d) := by
  rw [xcLS1_tLet5]
  simp only [xcLS1_tlift_skel, Iso.refl_symm, whiskerLeftIso_refl', Iso.refl_trans]
  try rfl

/-- Letter 6 as a skeleton. -/
theorem xcLS1_tLet6_skel (d : TwoDualizableData A) :
    sinkBottomPast d.coevDual (xcLS1_tE7 d) =
    xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _
      (rebr (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)) (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)) (xcLS1_tLet6_br d)) _ _
      (xcLS1_tσ6 d) _ _ _ _ (xcLS1_tT6 d)
      (Word.eraseNat (xcLS1_tL6 d) (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) _ (xcLS1_tσ5 d) _
      (rebr ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) (xcLS1_tF6 d) (xcLS1_tLet6_brE d)) (Iso.refl _) := by
  rw [xcLS1_tLet6]
  simp only [xcLS1_tlift_skel, Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_trans, Iso.trans_refl]
  try rfl


/-- The pasted pair-grouping bookkeeping of the six letters (right-nested `squarePaste`, as `xcLS1_t_skel_paste` produces it). -/
abbrev xcLS1_tR (d : TwoDualizableData A) :=
  squarePaste (rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)) (xcLS1_tLet1_br d)) (squarePaste (rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d)) (xcLS1_tLet2_br d)) (squarePaste (rebr (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)) (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)) (xcLS1_tLet3_br d)) (squarePaste (rebr (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)) (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)) (xcLS1_tLet4_br d)) (squarePaste (rebr (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d)) (xcLS1_tLet5_br d)) (rebr (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)) (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)) (xcLS1_tLet6_br d))))))

/-- The composed fired bookkeeping of the six letters (the whiskered 1-cells written as `Word.eval` of the composite erased letters). -/
abbrev xcLS1_tRE (d : TwoDualizableData A) :=
  whiskerRightIso (rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (xcLS1_tF1 d) (xcLS1_tLet1_brE d)) (Word.comp ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)))))).eval ≪≫ whiskerLeftIso (xcLS1_tF1 d).eval (
    whiskerRightIso (rebr ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (xcLS1_tF2 d) (xcLS1_tLet2_brE d)) (Word.comp ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))))).eval ≪≫ whiskerLeftIso (xcLS1_tF2 d).eval (
    whiskerRightIso (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (xcLS1_tF3 d) (xcLS1_tLet3_brE d)) (Word.comp ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)))).eval ≪≫ whiskerLeftIso (xcLS1_tF3 d).eval (
    whiskerRightIso (rebr ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (xcLS1_tF4 d) (xcLS1_tLet4_brE d)) (Word.comp ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))).eval ≪≫ whiskerLeftIso (xcLS1_tF4 d).eval (
    whiskerRightIso (rebr ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) (xcLS1_tF5 d) (xcLS1_tLet5_brE d)) ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)).eval ≪≫ whiskerLeftIso (xcLS1_tF5 d).eval (rebr ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) (xcLS1_tF6 d) (xcLS1_tLet6_brE d))))))

end

end Station

end TwoDualizableData

end Cattrace
