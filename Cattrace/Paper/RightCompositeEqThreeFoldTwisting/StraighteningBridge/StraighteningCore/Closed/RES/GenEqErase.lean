import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.Gen

/-!
# (GEN_eq), step (C), the slot erased per word: the 75 slotted words of the landed prefix at `Z := 𝟙 (A ⊗ d.dual)` ARE GEN's words

Node `lem_rcg_gen_eq_landed`, step (C) (G1 hand RS, 2026-11-17). The landed prefix of `rcGenLanded` — `rcrUnitRemove⁻¹ ≫ pentRnA (𝟙 X) ≫
pentRNA_eq_NB (𝟙 X) ≫ (pentRnB (𝟙 X))⁻¹ ≫ pentRFrameBOpen⁻¹ ≫ pentREB`, `X = A ⊗ d.dual` — runs through the slotted words `pentRnAWord0..58 Z`
and `pentRnBWord15..0 Z` with the unit slot `Z = 𝟙 X` as a letter (bare, or conjugated by the associators: `assocInv A d.dual R ≫ (Z ⊗ₘ 𝟙 R) ≫
assoc A d.dual R`). GEN's words `GENWord0..64` are the same words without that letter: deleting the slot factor from the Lean text of the slotted
word gives the GEN word's text verbatim (75/75, `data/c_head.json`), and GEN's 64 steps are the landed prefix's 64 non-slot cells in order (the
10 slot moves `Z past …` and the 3 whole cells have no GEN step). So every slotted word at the unit slot EQUALS its GEN word as a 1-cell, by
`unitSlotId_src_eq_tgt_assoc` (WholeCells.lean) or `Category.id_comp` alone — the equations below, one per landed word (`rcgEraseA k` for
`pentRnAWord k`, `rcgEraseB k` for `pentRnBWord k`; `GENWord0 = rcrS0`). They are the `Route.cast` / `hX` equations of the head's landed side
(RA's INTERFACE v4.1, layer R: a core supplies the per-word equation), and the objects of the erasure casts if (C) is closed by transport instead.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `pentRnAWord0 (𝟙 X)` is `GENWord0` (= rcrS0): the slot letter at position 10 (`Ey, bp, Eb, Ca, N, Cc, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA0 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord0 d M N P (𝟙 (A ⊗ d.dual)) = GENWord0 d M N P := by
  simp only [pentRnAWord0, GENWord0, rcrS0, Category.id_comp]

/-- `pentRnAWord1 (𝟙 X)` is `GENWord1`: the slot letter at position 10 (`Ey, bp, Eb, Ca, Cc, N, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord1 d M N P (𝟙 (A ⊗ d.dual)) = GENWord1 d M N P := by
  simp only [pentRnAWord1, GENWord1, Category.id_comp]

/-- `pentRnAWord2 (𝟙 X)` is `GENWord2`: the slot letter at position 10 (`Ey, bp, Eb, Cc, Ca, N, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA2 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord2 d M N P (𝟙 (A ⊗ d.dual)) = GENWord2 d M N P := by
  simp only [pentRnAWord2, GENWord2, Category.id_comp]

/-- `pentRnAWord3 (𝟙 X)` is `GENWord3`: the slot letter at position 10 (`Ey, bp, Cc, Eb, Ca, N, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA3 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord3 d M N P (𝟙 (A ⊗ d.dual)) = GENWord3 d M N P := by
  simp only [pentRnAWord3, GENWord3, Category.id_comp]

/-- `pentRnAWord4 (𝟙 X)` is `GENWord4`: the slot letter at position 10 (`Ey, Cc, bp, Eb, Ca, N, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA4 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord4 d M N P (𝟙 (A ⊗ d.dual)) = GENWord4 d M N P := by
  simp only [pentRnAWord4, GENWord4, Category.id_comp]

/-- `pentRnAWord5 (𝟙 X)` is `GENWord5`: the slot letter at position 10 (`Cc, Ey, bp, Eb, Ca, N, Ed, E8, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA5 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord5 d M N P (𝟙 (A ⊗ d.dual)) = GENWord5 d M N P := by
  simp only [pentRnAWord5, GENWord5, Category.id_comp]

/-- `pentRnAWord6 (𝟙 X)` is `GENWord6`: the slot letter at position 10 (`Cc, Ey, bp, Eb, Ca, N, E8, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA6 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord6 d M N P (𝟙 (A ⊗ d.dual)) = GENWord6 d M N P := by
  simp only [pentRnAWord6, GENWord6, Category.id_comp]

/-- `pentRnAWord7 (𝟙 X)` is `GENWord7`: the slot letter at position 10 (`Cc, Ey, bp, Eb, Ca, E8, N, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA7 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord7 d M N P (𝟙 (A ⊗ d.dual)) = GENWord7 d M N P := by
  simp only [pentRnAWord7, GENWord7, Category.id_comp]

/-- `pentRnAWord8 (𝟙 X)` is `GENWord8`: the slot letter at position 10 (`Cc, Ey, bp, Eb, E8, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA8 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord8 d M N P (𝟙 (A ⊗ d.dual)) = GENWord8 d M N P := by
  simp only [pentRnAWord8, GENWord8, Category.id_comp]

/-- `pentRnAWord9 (𝟙 X)` is `GENWord9`: the slot letter at position 10 (`Cc, Ey, bp, E8, Eb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA9 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord9 d M N P (𝟙 (A ⊗ d.dual)) = GENWord9 d M N P := by
  simp only [pentRnAWord9, GENWord9, Category.id_comp]

/-- `pentRnAWord10 (𝟙 X)` is `GENWord10`: the slot letter at position 10 (`Cc, Ey, E8, bp, Eb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA10 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord10 d M N P (𝟙 (A ⊗ d.dual)) = GENWord10 d M N P := by
  simp only [pentRnAWord10, GENWord10, Category.id_comp]

/-- `pentRnAWord11 (𝟙 X)` is `GENWord11`: the slot letter at position 10 (`Cc, E8, Ey, bp, Eb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 10 of 14, bare. -/
theorem rcgEraseA11 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord11 d M N P (𝟙 (A ⊗ d.dual)) = GENWord11 d M N P := by
  simp only [pentRnAWord11, GENWord11, Category.id_comp]

/-- `pentRnAWord12 (𝟙 X)` is `GENWord12`: the slot letter at position 11 (`Cc, E8, Ey, jEy, bp, Eb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 11 of 15, bare. -/
theorem rcgEraseA12 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord12 d M N P (𝟙 (A ⊗ d.dual)) = GENWord12 d M N P := by
  simp only [pentRnAWord12, GENWord12, Category.id_comp]

/-- `pentRnAWord13 (𝟙 X)` is `GENWord13`: the slot letter at position 12 (`Cc, E8, Ey, jEy, bp, Eb, jEb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 12 of 16, bare. -/
theorem rcgEraseA13 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord13 d M N P (𝟙 (A ⊗ d.dual)) = GENWord13 d M N P := by
  simp only [pentRnAWord13, GENWord13, Category.id_comp]

/-- `pentRnAWord14 (𝟙 X)` is `GENWord14`: the slot letter at position 12 (`Cc, E8, Ey, jEy, Eb, bp, jEb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 12 of 16, bare. -/
theorem rcgEraseA14 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord14 d M N P (𝟙 (A ⊗ d.dual)) = GENWord14 d M N P := by
  simp only [pentRnAWord14, GENWord14, Category.assoc, Category.id_comp]

/-- `pentRnAWord15 (𝟙 X)` is `GENWord15`: the slot letter at position 12 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Ca, N, Ed, P, C2, Z, M, b, E6`), factor 12 of 16, bare. -/
theorem rcgEraseA15 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord15 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord15, GENWord15, Category.assoc, Category.id_comp]

/-- `pentRnAWord16 (𝟙 X)` is `GENWord15`: the slot letter at position 11 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Ca, N, Ed, P, Z, C2, M, b, E6`), factor 11 of 16, conjugated. -/
theorem rcgEraseA16 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord16 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord16, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord17 (𝟙 X)` is `GENWord15`: the slot letter at position 10 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Ca, N, Ed, Z, P, C2, M, b, E6`), factor 10 of 16, conjugated. -/
theorem rcgEraseA17 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord17 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord17, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord18 (𝟙 X)` is `GENWord15`: the slot letter at position 9 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Ca, N, Z, Ed, P, C2, M, b, E6`), factor 9 of 16, conjugated. -/
theorem rcgEraseA18 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord18 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord18, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord19 (𝟙 X)` is `GENWord15`: the slot letter at position 8 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Ca, Z, N, Ed, P, C2, M, b, E6`), factor 8 of 16, conjugated. -/
theorem rcgEraseA19 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord19 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord19, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord20 (𝟙 X)` is `GENWord15`: the slot letter at position 7 (`Cc, E8, Ey, Eb, jEy, bp, jEb, Z, Ca, N, Ed, P, C2, M, b, E6`), factor 7 of 16, conjugated. -/
theorem rcgEraseA20 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord20 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord20, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord21 (𝟙 X)` is `GENWord15`: the slot letter at position 6 (`Cc, E8, Ey, Eb, jEy, bp, Z, jEb, Ca, N, Ed, P, C2, M, b, E6`), factor 6 of 16, conjugated. -/
theorem rcgEraseA21 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord21 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord21, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord22 (𝟙 X)` is `GENWord15`: the slot letter at position 5 (`Cc, E8, Ey, Eb, jEy, Z, bp, jEb, Ca, N, Ed, P, C2, M, b, E6`), factor 5 of 16, conjugated. -/
theorem rcgEraseA22 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord22 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord22, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord23 (𝟙 X)` is `GENWord15`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, Ca, N, Ed, P, C2, M, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA23 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord23 d M N P (𝟙 (A ⊗ d.dual)) = GENWord15 d M N P := by
  simp only [pentRnAWord23, GENWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord24 (𝟙 X)` is `GENWord16`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, Ca, N, Ed, P, M, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA24 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord24 d M N P (𝟙 (A ⊗ d.dual)) = GENWord16 d M N P := by
  simp only [pentRnAWord24, GENWord16, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord25 (𝟙 X)` is `GENWord17`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, Ca, N, Ed, M, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA25 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord25 d M N P (𝟙 (A ⊗ d.dual)) = GENWord17 d M N P := by
  simp only [pentRnAWord25, GENWord17, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord26 (𝟙 X)` is `GENWord18`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, Ca, N, M, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA26 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord26 d M N P (𝟙 (A ⊗ d.dual)) = GENWord18 d M N P := by
  simp only [pentRnAWord26, GENWord18, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord27 (𝟙 X)` is `GENWord19`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, Ca, M, N, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA27 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord27 d M N P (𝟙 (A ⊗ d.dual)) = GENWord19 d M N P := by
  simp only [pentRnAWord27, GENWord19, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord28 (𝟙 X)` is `GENWord20`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, jEb, M, Ca, N, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA28 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord28 d M N P (𝟙 (A ⊗ d.dual)) = GENWord20 d M N P := by
  simp only [pentRnAWord28, GENWord20, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord29 (𝟙 X)` is `GENWord21`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, bp, M, jEb, Ca, N, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA29 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord29 d M N P (𝟙 (A ⊗ d.dual)) = GENWord21 d M N P := by
  simp only [pentRnAWord29, GENWord21, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord30 (𝟙 X)` is `GENWord22`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, jEy, M, bp, jEb, Ca, N, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA30 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord30 d M N P (𝟙 (A ⊗ d.dual)) = GENWord22 d M N P := by
  simp only [pentRnAWord30, GENWord22, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord31 (𝟙 X)` is `GENWord23`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, jEy, bp, jEb, Ca, N, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA31 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord31 d M N P (𝟙 (A ⊗ d.dual)) = GENWord23 d M N P := by
  simp only [pentRnAWord31, GENWord23, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord32 (𝟙 X)` is `GENWord24`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, jEy, bp, jEb, N, Ca, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA32 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord32 d M N P (𝟙 (A ⊗ d.dual)) = GENWord24 d M N P := by
  simp only [pentRnAWord32, GENWord24, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord33 (𝟙 X)` is `GENWord25`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, jEy, bp, N, jEb, Ca, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA33 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord33 d M N P (𝟙 (A ⊗ d.dual)) = GENWord25 d M N P := by
  simp only [pentRnAWord33, GENWord25, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord34 (𝟙 X)` is `GENWord26`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, jEy, N, bp, jEb, Ca, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA34 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord34 d M N P (𝟙 (A ⊗ d.dual)) = GENWord26 d M N P := by
  simp only [pentRnAWord34, GENWord26, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord35 (𝟙 X)` is `GENWord27`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, jEy, bp, jEb, Ca, Ed, P, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA35 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord35 d M N P (𝟙 (A ⊗ d.dual)) = GENWord27 d M N P := by
  simp only [pentRnAWord35, GENWord27, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord36 (𝟙 X)` is `GENWord28`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, jEy, bp, jEb, Ca, P, Ed, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA36 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord36 d M N P (𝟙 (A ⊗ d.dual)) = GENWord28 d M N P := by
  simp only [pentRnAWord36, GENWord28, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord37 (𝟙 X)` is `GENWord29`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, jEy, bp, jEb, P, Ca, Ed, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA37 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord37 d M N P (𝟙 (A ⊗ d.dual)) = GENWord29 d M N P := by
  simp only [pentRnAWord37, GENWord29, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord38 (𝟙 X)` is `GENWord30`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, jEy, bp, P, jEb, Ca, Ed, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA38 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord38 d M N P (𝟙 (A ⊗ d.dual)) = GENWord30 d M N P := by
  simp only [pentRnAWord38, GENWord30, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord39 (𝟙 X)` is `GENWord31`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, jEy, P, bp, jEb, Ca, Ed, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA39 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord39 d M N P (𝟙 (A ⊗ d.dual)) = GENWord31 d M N P := by
  simp only [pentRnAWord39, GENWord31, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord40 (𝟙 X)` is `GENWord32`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, Ca, Ed, C2, b, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA40 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord40 d M N P (𝟙 (A ⊗ d.dual)) = GENWord32 d M N P := by
  simp only [pentRnAWord40, GENWord32, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord41 (𝟙 X)` is `GENWord33`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, Ca, Ed, b, C2, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA41 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord41 d M N P (𝟙 (A ⊗ d.dual)) = GENWord33 d M N P := by
  simp only [pentRnAWord41, GENWord33, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord42 (𝟙 X)` is `GENWord34`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, Ca, b, Ed, C2, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA42 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord42 d M N P (𝟙 (A ⊗ d.dual)) = GENWord34 d M N P := by
  simp only [pentRnAWord42, GENWord34, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord43 (𝟙 X)` is `GENWord35`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, Ca, Ed, C2, E6`), factor 4 of 16, conjugated. -/
theorem rcgEraseA43 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord43 d M N P (𝟙 (A ⊗ d.dual)) = GENWord35 d M N P := by
  simp only [pentRnAWord43, GENWord35, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord44 (𝟙 X)` is `GENWord36`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, Ca, Ed, E6, C2`), factor 4 of 16, conjugated. -/
theorem rcgEraseA44 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord44 d M N P (𝟙 (A ⊗ d.dual)) = GENWord36 d M N P := by
  simp only [pentRnAWord44, GENWord36, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord45 (𝟙 X)` is `GENWord37`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, Ca, E6, Ed, C2`), factor 4 of 16, conjugated. -/
theorem rcgEraseA45 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord45 d M N P (𝟙 (A ⊗ d.dual)) = GENWord37 d M N P := by
  simp only [pentRnAWord45, GENWord37, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord46 (𝟙 X)` is `GENWord38`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, E6, Ca, Ed, C2`), factor 4 of 16, conjugated. -/
theorem rcgEraseA46 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord46 d M N P (𝟙 (A ⊗ d.dual)) = GENWord38 d M N P := by
  simp only [pentRnAWord46, GENWord38, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord47 (𝟙 X)` is `GENWord39`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, E6, Ca, Ed, C2`), factor 4 of 17, conjugated. -/
theorem rcgEraseA47 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord47 d M N P (𝟙 (A ⊗ d.dual)) = GENWord39 d M N P := by
  simp only [pentRnAWord47, GENWord39, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord48 (𝟙 X)` is `GENWord40`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, Ca, E6, Ed, C2`), factor 4 of 17, conjugated. -/
theorem rcgEraseA48 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord48 d M N P (𝟙 (A ⊗ d.dual)) = GENWord40 d M N P := by
  simp only [pentRnAWord48, GENWord40, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord49 (𝟙 X)` is `GENWord41`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, Ca, E6, Ed, C2`), factor 4 of 18, conjugated. -/
theorem rcgEraseA49 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord49 d M N P (𝟙 (A ⊗ d.dual)) = GENWord41 d M N P := by
  simp only [pentRnAWord49, GENWord41, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord50 (𝟙 X)` is `GENWord42`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, Ca, Ed, E6, C2`), factor 4 of 18, conjugated. -/
theorem rcgEraseA50 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord50 d M N P (𝟙 (A ⊗ d.dual)) = GENWord42 d M N P := by
  simp only [pentRnAWord50, GENWord42, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord51 (𝟙 X)` is `GENWord43`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, Ed, Ca, E6, C2`), factor 4 of 18, conjugated. -/
theorem rcgEraseA51 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord51 d M N P (𝟙 (A ⊗ d.dual)) = GENWord43 d M N P := by
  simp only [pentRnAWord51, GENWord43, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord52 (𝟙 X)` is `GENWord44`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, Ed, Ca, E6, C2`), factor 4 of 19, conjugated. -/
theorem rcgEraseA52 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord52 d M N P (𝟙 (A ⊗ d.dual)) = GENWord44 d M N P := by
  simp only [pentRnAWord52, GENWord44, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord53 (𝟙 X)` is `GENWord45`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, Ca, Ed, E6, C2`), factor 4 of 19, conjugated. -/
theorem rcgEraseA53 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord53 d M N P (𝟙 (A ⊗ d.dual)) = GENWord45 d M N P := by
  simp only [pentRnAWord53, GENWord45, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord54 (𝟙 X)` is `GENWord46`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, t4, Ca, Ed, E6, C2`), factor 4 of 20, conjugated. -/
theorem rcgEraseA54 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord54 d M N P (𝟙 (A ⊗ d.dual)) = GENWord46 d M N P := by
  simp only [pentRnAWord54, GENWord46, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord55 (𝟙 X)` is `GENWord47`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, t4, Ca, E6, Ed, C2`), factor 4 of 20, conjugated. -/
theorem rcgEraseA55 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord55 d M N P (𝟙 (A ⊗ d.dual)) = GENWord47 d M N P := by
  simp only [pentRnAWord55, GENWord47, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord56 (𝟙 X)` is `GENWord48`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, t4, E6, Ca, Ed, C2`), factor 4 of 20, conjugated. -/
theorem rcgEraseA56 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord56 d M N P (𝟙 (A ⊗ d.dual)) = GENWord48 d M N P := by
  simp only [pentRnAWord56, GENWord48, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord57 (𝟙 X)` is `GENWord49`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, t4, E6, Ed, Ca, C2`), factor 4 of 20, conjugated. -/
theorem rcgEraseA57 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord57 d M N P (𝟙 (A ⊗ d.dual)) = GENWord49 d M N P := by
  simp only [pentRnAWord57, GENWord49, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnAWord58 (𝟙 X)` is `GENWord50`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, jEy, bp, jEb, b, t1, t2, t3, t4, E6, Ed, C2, Ca`), factor 4 of 20, conjugated. -/
theorem rcgEraseA58 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord58 d M N P (𝟙 (A ⊗ d.dual)) = GENWord50 d M N P := by
  simp only [pentRnAWord58, GENWord50, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord15 (𝟙 X)` is `GENWord51`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, P, G2a, G2b, G1, E6, Ed, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB15 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord15 d M N P (𝟙 (A ⊗ d.dual)) = GENWord51 d M N P := by
  simp only [pentRnBWord15, GENWord51, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord14 (𝟙 X)` is `GENWord52`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, G2a, P, G2b, G1, E6, Ed, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB14 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord14 d M N P (𝟙 (A ⊗ d.dual)) = GENWord52 d M N P := by
  simp only [pentRnBWord14, GENWord52, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord13 (𝟙 X)` is `GENWord53`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, G2a, G2b, P, G1, E6, Ed, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB13 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord13 d M N P (𝟙 (A ⊗ d.dual)) = GENWord53 d M N P := by
  simp only [pentRnBWord13, GENWord53, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord12 (𝟙 X)` is `GENWord54`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, G2a, G2b, G1, P, E6, Ed, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB12 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord12 d M N P (𝟙 (A ⊗ d.dual)) = GENWord54 d M N P := by
  simp only [pentRnBWord12, GENWord54, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord11 (𝟙 X)` is `GENWord55`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, G2a, G2b, G1, E6, P, Ed, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB11 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord11 d M N P (𝟙 (A ⊗ d.dual)) = GENWord55 d M N P := by
  simp only [pentRnBWord11, GENWord55, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord10 (𝟙 X)` is `GENWord56`: the slot letter at position 4 (`Cc, E8, Ey, Eb, Z, M, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 4 of 15, conjugated. -/
theorem rcgEraseB10 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord10 d M N P (𝟙 (A ⊗ d.dual)) = GENWord56 d M N P := by
  simp only [pentRnBWord10, GENWord56, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord9 (𝟙 X)` is `GENWord56`: the slot letter at position 3 (`Cc, E8, Ey, Z, Eb, M, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 3 of 15, conjugated. -/
theorem rcgEraseB9 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord9 d M N P (𝟙 (A ⊗ d.dual)) = GENWord56 d M N P := by
  simp only [pentRnBWord9, GENWord56, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord8 (𝟙 X)` is `GENWord57`: the slot letter at position 3 (`Cc, E8, Ey, Z, M, Eb, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 3 of 15, conjugated. -/
theorem rcgEraseB8 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord8 d M N P (𝟙 (A ⊗ d.dual)) = GENWord57 d M N P := by
  simp only [pentRnBWord8, GENWord57, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord7 (𝟙 X)` is `GENWord57`: the slot letter at position 2 (`Cc, E8, Z, Ey, M, Eb, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB7 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord7 d M N P (𝟙 (A ⊗ d.dual)) = GENWord57 d M N P := by
  simp only [pentRnBWord7, GENWord57, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord6 (𝟙 X)` is `GENWord58`: the slot letter at position 2 (`Cc, E8, Z, M, Ey, Eb, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB6 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord6 d M N P (𝟙 (A ⊗ d.dual)) = GENWord58 d M N P := by
  simp only [pentRnBWord6, GENWord58, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord5 (𝟙 X)` is `GENWord59`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, Ey, N, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB5 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord5 d M N P (𝟙 (A ⊗ d.dual)) = GENWord59 d M N P := by
  simp only [pentRnBWord5, GENWord59, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord4 (𝟙 X)` is `GENWord60`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, N, Ey, G2a, G2b, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB4 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord4 d M N P (𝟙 (A ⊗ d.dual)) = GENWord60 d M N P := by
  simp only [pentRnBWord4, GENWord60, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord3 (𝟙 X)` is `GENWord61`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, N, G2a, Ey, G2b, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB3 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord3 d M N P (𝟙 (A ⊗ d.dual)) = GENWord61 d M N P := by
  simp only [pentRnBWord3, GENWord61, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord2 (𝟙 X)` is `GENWord62`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, N, G2a, G2b, Ey, G1, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB2 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord2 d M N P (𝟙 (A ⊗ d.dual)) = GENWord62 d M N P := by
  simp only [pentRnBWord2, GENWord62, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord1 (𝟙 X)` is `GENWord63`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, N, G2a, G2b, G1, Ey, E6, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB1 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord1 d M N P (𝟙 (A ⊗ d.dual)) = GENWord63 d M N P := by
  simp only [pentRnBWord1, GENWord63, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- `pentRnBWord0 (𝟙 X)` is `GENWord64`: the slot letter at position 2 (`Cc, E8, Z, M, Eb, N, G2a, G2b, G1, E6, Ey, Ed, P, C2, Ca`), factor 2 of 15, conjugated. -/
theorem rcgEraseB0 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord0 d M N P (𝟙 (A ⊗ d.dual)) = GENWord64 d M N P := by
  simp only [pentRnBWord0, GENWord64, Category.assoc, unitSlotId_src_eq_tgt_assoc]

end TwoDualizableData

end Cattrace
