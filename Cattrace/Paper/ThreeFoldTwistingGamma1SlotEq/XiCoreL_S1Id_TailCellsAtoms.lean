import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailAsmDefs

/-! # `XiCoreL_S1Id_TailCellsAtoms`: part 1 (the 1-cells and the first seven 2-cells). the atoms of the two segment cells with fixed types (G2 worker ad5f, 2026-10-27)

`xcLS1_tCell` and `xcLS1_uCell` are composites of fourteen 2-cells (the bookkeeping `rebr`s, the sink's forms `xcLS1_tSinkT/S`, the
transports, the unit removals, `xcLS1_tAInMerge`) between 1-cells that the library writes in several definitionally equal forms
(`(xcLS1_tHWZσ d).eval` and `(Word.fill (A ⊗ d.dual) (xcLS1_HWZ d)).eval`, `xcLS1_tail_S` and `xcLS1_tHWZσ`, …). Comparing two such
forms costs seconds each time it happens inside a unification, so this module names every 1-cell once (`xcLS1_tailC_*`, abbrevs),
declares every 2-cell at those names (`def`s, each checked once against the library's term by `dsimp` to the evaluated form), rewrites
the two cells and `xcLS1_tail_Ψ` in the names (`xcLS1_tailC_tCell_eq`, `uCell_eq`, `Ψ_eq`, by `rfl` after the same `dsimp`), and restates
(F) `xcLS1_firedErase`, (L) `xcLS1_ladder` and the composition of the two erased `rebr`s in the names. The proof of `xcLS1_tail_cells`
(XiCoreL_S1Id_TailCells) then applies its generic glue to these names syntactically. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-! ### The 1-cells -/
/-- The carried segment, word 39 (`s2^Z … s7`). -/
abbrev xcLS1_tailC_W (d : TwoDualizableData A) := (xcLS1_tW39 d).eval
/-- The fired segment, word 50 (`s1 … s7`). -/
abbrev xcLS1_tailC_W' (d : TwoDualizableData A) := (xcLS1_tW50 d).eval
/-- The sink's associator. -/
abbrev xcLS1_tailC_a (d : TwoDualizableData A) := (xcLS1_tAOut d).eval
/-- The sink without its associator, `(F ⊗ U_X) ⊙ L_X`. -/
abbrev xcLS1_tailC_K (d : TwoDualizableData A) := (d.coevDual ⊗ₘ 𝟙 (xcLS1_tX d).eval) ≫ lunit (xcLS1_tX d).eval
/-- The pair's bracketing at the head, `xcLS1_tAIn`. -/
abbrev xcLS1_tailC_I (d : TwoDualizableData A) := (xcLS1_tAIn d).eval
/-- The hole-word `xcLS1_HWZ` with the pair `A ⊗ d.dual` in the hole. -/
abbrev xcLS1_tailC_Hσ (d : TwoDualizableData A) := (Word.fill (A ⊗ d.dual) (xcLS1_HWZ d)).eval
/-- The hole-word `xcLS1_HWPi` with the pair `A ⊗ d.dual` in the hole. -/
abbrev xcLS1_tailC_HPiσ (d : TwoDualizableData A) := (Word.fill (A ⊗ d.dual) (xcLS1_HWPi d)).eval
/-- The sink on the hole at the tail, `t.hom F`. -/
abbrev xcLS1_tailC_hT (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_HWZ d).tgt
/-- The unit removal at the tail, `ε_t`. -/
abbrev xcLS1_tailC_εT (d : TwoDualizableData A) := Obj.eraseHom (xcLS1_HWZ d).tgt
/-- The sink on the hole at the head, `s.hom F`. -/
abbrev xcLS1_tailC_hS (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_HWZ d).src
/-- The hole-word `xcLS1_HWZ` with the unit in the hole. -/
abbrev xcLS1_tailC_HZI (d : TwoDualizableData A) := (Word.fill (unitObj B) (xcLS1_HWZ d)).eval
/-- The hole-word `xcLS1_HWPi` with the unit in the hole. -/
abbrev xcLS1_tailC_HPiI (d : TwoDualizableData A) := (Word.fill (unitObj B) (xcLS1_HWPi d)).eval
/-- The unit removal at the head, `ε_s`. -/
abbrev xcLS1_tailC_εS (d : TwoDualizableData A) := Obj.eraseHom (xcLS1_HWZ d).src
/-- The erased station `xcLS1_feHWZe`. -/
abbrev xcLS1_tailC_eZ (d : TwoDualizableData A) := (xcLS1_feHWZe d).eval
/-- The erased station `xcLS1_feHWPie`. -/
abbrev xcLS1_tailC_ePi (d : TwoDualizableData A) := (xcLS1_feHWPie d).eval
/-- The fired letters of word 45. -/
abbrev xcLS1_tailC_W45 (d : TwoDualizableData A) := (xcLS1_tW45 d).eval
/-- The sink at the head under the two letters, before the associator is merged. -/
abbrev xcLS1_tailC_M (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tY d).eval) ≫ lunit (xcLS1_tY d).eval))
/-- Word 45's sink letter. -/
abbrev xcLS1_tailC_M' (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (xcLS1_tY d).eval)

/-! ### The 2-cells, at the named 1-cells -/
/-- G4's bracketing of the segment to the hole-word's (`xcLS1_tBr39`). -/
def xcLS1_tailC_r₁ (d : TwoDualizableData A) : xcLS1_tailC_W d ≫ xcLS1_tailC_a d ≅ xcLS1_tailC_I d ≫ xcLS1_tailC_Hσ d := by
  have h := rebr (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)) (xcLS1_tBr39 d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The sink's form at the tail, `xcLS1_tSinkT`. -/
def xcLS1_tailC_sT (d : TwoDualizableData A) : xcLS1_tailC_hT d ≫ xcLS1_tailC_εT d ≅ xcLS1_tailC_K d := by
  have h := xcLS1_tSinkT d
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The transport of `xcLS1_HWZ` along the sink. -/
def xcLS1_tailC_nZ (d : TwoDualizableData A) : xcLS1_tailC_hS d ≫ xcLS1_tailC_HZI d ≅ xcLS1_tailC_Hσ d ≫ xcLS1_tailC_hT d := by
  have h := Word.transport d.coevDual (xcLS1_HWZ d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The unit removal of `xcLS1_HWZ`. -/
def xcLS1_tailC_eZn (d : TwoDualizableData A) : xcLS1_tailC_εS d ≫ xcLS1_tailC_eZ d ≅ xcLS1_tailC_HZI d ≫ xcLS1_tailC_εT d := by
  have h := Word.eraseNat (xcLS1_HWZ d) (xcLS1_feHWZp d) (xcLS1_feHWZh d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The sink's form at the head, `xcLS1_tSinkS`. -/
def xcLS1_tailC_sS (d : TwoDualizableData A) : xcLS1_tailC_hS d ≫ xcLS1_tailC_εS d ≅ xcLS1_tailC_M d := by
  have h := xcLS1_tSinkS d
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- The erased station to the fired letters (`xcLS1_tBr45`). -/
def xcLS1_tailC_re₁ (d : TwoDualizableData A) : xcLS1_tailC_eZ d ≅ xcLS1_tailC_W45 d := by
  have h := rebr (xcLS1_feHWZe d) (xcLS1_tW45 d) (xcLS1_tBr45 d)
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h
/-- `xcLS1_tAInMerge`. -/
def xcLS1_tailC_mrg (d : TwoDualizableData A) : xcLS1_tailC_I d ≫ xcLS1_tailC_M d ≅ xcLS1_tailC_M' d := by
  have h := xcLS1_tAInMerge d
  dsimp only [xcLS1_tailC_W, xcLS1_tailC_W', xcLS1_tailC_a, xcLS1_tailC_K, xcLS1_tailC_I, xcLS1_tailC_Hσ, xcLS1_tailC_HPiσ, xcLS1_tailC_hT, xcLS1_tailC_εT, xcLS1_tailC_hS, xcLS1_tailC_HZI, xcLS1_tailC_HPiI, xcLS1_tailC_εS, xcLS1_tailC_eZ, xcLS1_tailC_ePi, xcLS1_tailC_W45, xcLS1_tailC_M, xcLS1_tailC_M', xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAIn, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_tHWZσ, xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval, Word.src, Word.tgt, wlIso, sinkAtF] at h ⊢
  exact h

end

end TwoDualizableData

end Cattrace
