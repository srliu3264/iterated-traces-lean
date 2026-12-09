import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCellsAtoms

/-! # `XiCoreL_S1Id_TailCellsAtoms2`: the atoms of the two segment cells, part 2 (the last seven 2-cells; see XiCoreL_S1Id_TailCellsAtoms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The fired letters to the erased station of `xcLS1_HWPi` (`xcLS1_tBr45'`). -/
def xcLS1_tailC_re₂ (d : TwoDualizableData A) : xcLS1_tailC_W45 d ≅ xcLS1_tailC_ePi d := by
  have h := rebr (xcLS1_tW45 d) (xcLS1_feHWPie d) (xcLS1_tBr45' d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The unit removal of `xcLS1_HWPi`. -/
def xcLS1_tailC_ePin (d : TwoDualizableData A) : xcLS1_tailC_εS d ≫ xcLS1_tailC_ePi d ≅ xcLS1_tailC_HPiI d ≫ xcLS1_tailC_εT d := by
  have h := Word.eraseNat (xcLS1_HWPi d) (xcLS1_feHWPip d) (xcLS1_feHWPih d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The transport of `xcLS1_HWPi` along the sink. -/
def xcLS1_tailC_nPi (d : TwoDualizableData A) : xcLS1_tailC_hS d ≫ xcLS1_tailC_HPiI d ≅ xcLS1_tailC_HPiσ d ≫ xcLS1_tailC_hT d := by
  have h := Word.transport d.coevDual (xcLS1_HWPi d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The hole-word's bracketing to G4's (`xcLS1_tBr50`). -/
def xcLS1_tailC_r₂ (d : TwoDualizableData A) : xcLS1_tailC_I d ≫ xcLS1_tailC_HPiσ d ≅ xcLS1_tailC_W' d ≫ xcLS1_tailC_a d := by
  have h := rebr (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)) (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (xcLS1_tBr50 d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The fired chain `xcLS1_cellH d 𝟙`. -/
def xcLS1_tailC_c₀ (d : TwoDualizableData A) : xcLS1_tailC_HZI d ≅ xcLS1_tailC_HPiI d := by
  have h := xcLS1_cellH d (unitObj B)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The chain on the pair, `xcLS1_cellH d (A ⊗ d.dual)`. -/
def xcLS1_tailC_c₁ (d : TwoDualizableData A) : xcLS1_tailC_Hσ d ≅ xcLS1_tailC_HPiσ d := by
  have h := xcLS1_cellH d (A ⊗ d.dual)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The erased stations' bookkeeping cell (`xcLS1_feBrE`). -/
def xcLS1_tailC_re (d : TwoDualizableData A) : xcLS1_tailC_eZ d ≅ xcLS1_tailC_ePi d := by
  have h := rebr (xcLS1_feHWZe d) (xcLS1_feHWPie d) (xcLS1_feBrE d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h

end

end TwoDualizableData

end Cattrace
