import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCellsAtoms2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder

/-! # `XiCoreL_S1Id_TailCellsAtoms4`: (F), (L) and the erased `rebr`s at the names (see XiCoreL_S1Id_TailCellsAtoms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-! ### (F), (L) and the erased `rebr`s at the names -/

/-- (F) `xcLS1_firedErase` at the names: the unit removals are modified by the erased `rebr` and the fired chain. -/
theorem xcLS1_tailC_F (d : TwoDualizableData A) :
    xcLS1_tailC_εS d ◁ (xcLS1_tailC_re d).hom ≫ (xcLS1_tailC_ePin d).hom = (xcLS1_tailC_eZn d).hom ≫ (xcLS1_tailC_c₀ d).hom ▷ xcLS1_tailC_εT d := by
  have h := xcLS1_firedErase d
  unfold IsModif at h
  unfold xcLS1_tailC_re xcLS1_tailC_ePin xcLS1_tailC_eZn xcLS1_tailC_c₀
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h

/-- (L) `xcLS1_ladder` at the names: the transports are modified by the fired chain and the chain on the pair. -/
theorem xcLS1_tailC_L (d : TwoDualizableData A) :
    xcLS1_tailC_hS d ◁ (xcLS1_tailC_c₀ d).hom ≫ (xcLS1_tailC_nPi d).hom = (xcLS1_tailC_nZ d).hom ≫ (xcLS1_tailC_c₁ d).hom ▷ xcLS1_tailC_hT d := by
  have h := xcLS1_ladder d
  unfold IsModif at h
  unfold xcLS1_tailC_c₀ xcLS1_tailC_nPi xcLS1_tailC_nZ xcLS1_tailC_c₁
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h

/-- The two erased `rebr`s compose to the erased stations' bookkeeping cell (`rebr_trans`). -/
theorem xcLS1_tailC_hre (d : TwoDualizableData A) : xcLS1_tailC_re₁ d ≪≫ xcLS1_tailC_re₂ d = xcLS1_tailC_re d :=
  rebr_trans (xcLS1_feHWZe d) (xcLS1_tW45 d) (xcLS1_feHWPie d) (xcLS1_tBr45 d) (xcLS1_tBr45' d)

end

end TwoDualizableData

end Cattrace
