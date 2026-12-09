import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCellsAtoms2

/-! # `XiCoreL_S1Id_TailCellsAtoms3`: `xcLS1_tCell`, `xcLS1_uCell` and `xcLS1_tail_Ψ` at the names (see XiCoreL_S1Id_TailCellsAtoms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section


/-! ### The two cells and `xcLS1_tail_Ψ` at the names -/

/-- `xcLS1_tCell` at the names. -/
theorem xcLS1_tailC_tCell_eq (d : TwoDualizableData A) :
    xcLS1_tCell d = ((α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tailC_r₁ d) (xcLS1_tailC_K d) ≪≫ whiskerLeftIso (xcLS1_tailC_I d ≫ xcLS1_tailC_Hσ d) (xcLS1_tailC_sT d).symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (xcLS1_tailC_I d) ((α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tailC_nZ d).symm (xcLS1_tailC_εT d) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (xcLS1_tailC_hS d) (xcLS1_tailC_eZn d).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tailC_sS d) (xcLS1_tailC_eZ d) ≪≫
          whiskerLeftIso (xcLS1_tailC_M d) (xcLS1_tailC_re₁ d)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tailC_mrg d) (xcLS1_tailC_W45 d)) := by
  unfold xcLS1_tCell
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF]
  rfl

/-- `xcLS1_uCell` at the names. -/
theorem xcLS1_tailC_uCell_eq (d : TwoDualizableData A) :
    xcLS1_uCell d = (whiskerRightIso (xcLS1_tailC_mrg d).symm (xcLS1_tailC_W45 d) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (xcLS1_tailC_I d) (whiskerLeftIso (xcLS1_tailC_M d) (xcLS1_tailC_re₂ d) ≪≫ whiskerRightIso (xcLS1_tailC_sS d).symm (xcLS1_tailC_ePi d) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (xcLS1_tailC_hS d) (xcLS1_tailC_ePin d) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tailC_nPi d) (xcLS1_tailC_εT d) ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerLeftIso (xcLS1_tailC_I d ≫ xcLS1_tailC_HPiσ d) (xcLS1_tailC_sT d) ≪≫ whiskerRightIso (xcLS1_tailC_r₂ d) (xcLS1_tailC_K d) ≪≫ α_ _ _ _) := by
  unfold xcLS1_uCell
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF]
  rfl

/-- `xcLS1_tail_Ψ` at the names: the two bookkeeping cells around the chain on the pair. -/
theorem xcLS1_tailC_Ψ_eq (d : TwoDualizableData A) :
    xcLS1_tail_Ψ d = xcLS1_tailC_r₁ d ≪≫ whiskerLeftIso (xcLS1_tailC_I d) (xcLS1_tailC_c₁ d) ≪≫ xcLS1_tailC_r₂ d := by
  unfold xcLS1_tail_Ψ xcLS1_tail_cellHs
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF]
  rfl


end

end TwoDualizableData

end Cattrace
