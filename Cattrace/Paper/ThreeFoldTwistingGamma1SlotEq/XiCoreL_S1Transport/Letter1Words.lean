import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters

/-! # `XiCoreL_S1Transport.Letter1Words`: letter 1 (`s2^Z`, Z shape under the prefix strands `A A*`) — the template instance and the braids facts

G1 worker (D1 taker), 2026-10-27. Prefix `xcLS1_tL1`. No `sorry`. The Z template `xcLS1_tZtplh` (Shapes_stmt) at letter 1's data (`W = A`,
bundle `Z = A A*`, rest `T = A* A* A`, the unnested `Zn = A A* A A* A* A` (station 0's strands after the pair) and the re-nested
`Zn' = A A* A* A* A` (station 1's), G4's nesting letters `E = a•_{A,A*,A⊗T}` and `E' = a_{A,A*,T}` of `g1eBSinkZAcross1`) under the prefix
strands `A A*` (`L1g := A ◁ A* ◁ tpl`, G4's bracketing: the brick is `tlComp₂₂ A (tlComp₂₂ A* (…))`), its ten-strand form, the idle
cells and unit constraints, and the four braids facts against the station's own letter `xcLS1_tL1` (nine letters, each under
`A ◁ A* ◁`) — the inputs of the reshaping in `Letter1Sq`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

set_option linter.unusedSimpArgs false

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The strands as `Option B` atoms. -/
abbrev xcLS1_tL1_oA (_d : TwoDualizableData A) : Obj (Option B) := Obj.atom (some A)
abbrev xcLS1_tL1_oD (d : TwoDualizableData A) : Obj (Option B) := Obj.atom (some d.dual)

/-- Letter 1's data for the Z template: the bundle `Z = A A*`, the rest `T = A* A* A`, the unnested `Zn = A A* A A* A* A` (station 0's
strands after the pair, `xcLS1_tRh0`) and the re-nested `Zn' = A A* A* A* A` (station 1's, `xcLS1_tRh1`). -/
abbrev xcLS1_tL1_Zh (d : TwoDualizableData A) : Obj (Option B) := (xcLS1_tL1_oA d).tensor (xcLS1_tL1_oD d)
abbrev xcLS1_tL1_Th (d : TwoDualizableData A) : Obj (Option B) :=
  (xcLS1_tL1_oD d).tensor ((xcLS1_tL1_oD d).tensor (xcLS1_tL1_oA d))
abbrev xcLS1_tL1_Znh (d : TwoDualizableData A) : Obj (Option B) :=
  (xcLS1_tL1_oA d).tensor ((xcLS1_tL1_oD d).tensor ((xcLS1_tL1_oA d).tensor (xcLS1_tL1_Th d)))
abbrev xcLS1_tL1_Zn'h (d : TwoDualizableData A) : Obj (Option B) := (xcLS1_tL1_oA d).tensor ((xcLS1_tL1_oD d).tensor (xcLS1_tL1_Th d))

/-- G4's nesting `E = a•_{A,A*,A⊗T}` (`g1eBSinkZAcross1`'s) lifted to `Option B`. -/
abbrev xcLS1_tL1_Eh (d : TwoDualizableData A) : Word (xcLS1_tL1_Znh d) ((xcLS1_tL1_Zh d).tensor ((xcLS1_tL1_oA d).tensor (xcLS1_tL1_Th d))) :=
  Word.assocInv (xcLS1_tL1_oA d) (xcLS1_tL1_oD d) ((xcLS1_tL1_oA d).tensor (xcLS1_tL1_Th d))

/-- G4's re-nesting `E' = a_{A,A*,T}` lifted to `Option B`. -/
abbrev xcLS1_tL1_E'h (d : TwoDualizableData A) : Word ((xcLS1_tL1_Zh d).tensor (xcLS1_tL1_Th d)) (xcLS1_tL1_Zn'h d) :=
  Word.assoc (xcLS1_tL1_oA d) (xcLS1_tL1_oD d) (xcLS1_tL1_Th d)

/-- The Z template at letter 1's data, and the G4-shaped letter: the template under the prefix strands `A A*`. -/
abbrev xcLS1_tL1_inner (d : TwoDualizableData A) :=
  xcLS1_tZtplh A (xcLS1_tL1_Zh d) (xcLS1_tL1_Th d) (xcLS1_tL1_Znh d) (xcLS1_tL1_Zn'h d) (xcLS1_tL1_Eh d) (xcLS1_tL1_E'h d)
abbrev xcLS1_tL1g (d : TwoDualizableData A) := Word.whiskerL (xcLS1_tL1_oA d) (Word.whiskerL (xcLS1_tL1_oD d) (xcLS1_tL1_inner d))

theorem xcLS1_tL1g_proper (d : TwoDualizableData A) : (xcLS1_tL1g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL1g_holes (d : TwoDualizableData A) : (xcLS1_tL1g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The `B`-level data: the objects and the nesting words (the hole-free forms filled at the unit, written out). -/
abbrev xcLS1_tL1_Z (d : TwoDualizableData A) : Obj B := (Obj.atom A).tensor (Obj.atom d.dual)
abbrev xcLS1_tL1_T (d : TwoDualizableData A) : Obj B := (Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))
abbrev xcLS1_tL1_Zn (d : TwoDualizableData A) : Obj B := (Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (xcLS1_tL1_T d)))
abbrev xcLS1_tL1_Zn' (d : TwoDualizableData A) : Obj B := (Obj.atom A).tensor ((Obj.atom d.dual).tensor (xcLS1_tL1_T d))
abbrev xcLS1_tL1_Ew (d : TwoDualizableData A) : Word (xcLS1_tL1_Zn d) ((xcLS1_tL1_Z d).tensor ((Obj.atom A).tensor (xcLS1_tL1_T d))) :=
  Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (xcLS1_tL1_T d))
abbrev xcLS1_tL1_E'w (d : TwoDualizableData A) : Word ((xcLS1_tL1_Z d).tensor (xcLS1_tL1_T d)) (xcLS1_tL1_Zn' d) :=
  Word.assoc (Obj.atom A) (Obj.atom d.dual) (xcLS1_tL1_T d)

/-- The G4-shaped letter on the ten strands (the pair's two strands substituted for the hole). -/
abbrev xcLS1_tL1gσ (d : TwoDualizableData A) := ((xcLS1_tL1g d).subst (xcLS1_tPair d)).fill (unitObj B)

/-- The idle cells of the bundle, the rest and the two nested forms, and their unit constraints. -/
abbrev xcLS1_tL1_eZ (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_tL1_Zh d)
abbrev xcLS1_tL1_eT (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_tL1_Th d)
abbrev xcLS1_tL1_en (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_tL1_Znh d)
abbrev xcLS1_tL1_en' (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_tL1_Zn'h d)
abbrev xcLS1_tL1_ιZ (d : TwoDualizableData A) : xcLS1_tL1_eZ d ≅ 𝟙 (xcLS1_tL1_Z d).eval := Obj.homIdIso (unitObj B) (xcLS1_tL1_Zh d)
abbrev xcLS1_tL1_ιT (d : TwoDualizableData A) : xcLS1_tL1_eT d ≅ 𝟙 (xcLS1_tL1_T d).eval := Obj.homIdIso (unitObj B) (xcLS1_tL1_Th d)
abbrev xcLS1_tL1_ιn (d : TwoDualizableData A) : xcLS1_tL1_en d ≅ 𝟙 (xcLS1_tL1_Zn d).eval := Obj.homIdIso (unitObj B) (xcLS1_tL1_Znh d)
abbrev xcLS1_tL1_ιn' (d : TwoDualizableData A) : xcLS1_tL1_en' d ≅ 𝟙 (xcLS1_tL1_Zn' d).eval := Obj.homIdIso (unitObj B) (xcLS1_tL1_Zn'h d)

/-! ### Braids facts: the G4-shaped letter against the station's letter -/

theorem xcLS1_tL1_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_tL1g d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tL1 d)).braids := by
  simp only [xcLS1_tL1, xcLS1_tL1g, xcLS1_tL1_inner, xcLS1_tZtplh, xcLS1_tL1_Eh, xcLS1_tL1_E'h, xcLS1_tL1_Zh, xcLS1_tL1_Th, xcLS1_tL1_Znh,
    xcLS1_tL1_Zn'h, xcLS1_tL1_oA, xcLS1_tL1_oD, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc,
    List.nil_append, List.append_nil]

theorem xcLS1_tL1_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_tL1g d)).braids = (Word.fill (unitObj B) (xcLS1_tL1 d)).braids := by
  simp only [xcLS1_tL1, xcLS1_tL1g, xcLS1_tL1_inner, xcLS1_tZtplh, xcLS1_tL1_Eh, xcLS1_tL1_E'h, xcLS1_tL1_Zh, xcLS1_tL1_Th, xcLS1_tL1_Znh,
    xcLS1_tL1_Zn'h, xcLS1_tL1_oA, xcLS1_tL1_oD, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc,
    List.nil_append, List.append_nil]

theorem xcLS1_tL1_br_erase (d : TwoDualizableData A) :
    ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)).braids =
      ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)).braids := by
  simp only [xcLS1_tL1, xcLS1_tL1g, xcLS1_tL1_inner, xcLS1_tZtplh, xcLS1_tL1_Eh, xcLS1_tL1_E'h, xcLS1_tL1_Zh, xcLS1_tL1_Th, xcLS1_tL1_Znh,
    xcLS1_tL1_Zn'h, xcLS1_tL1_oA, xcLS1_tL1_oD, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase,
    Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tL1_br_σ (d : TwoDualizableData A) : (xcLS1_tL1gσ d).braids = (xcLS1_tL1σ d).braids := by
  simp only [xcLS1_tL1σ, xcLS1_tL1gσ, xcLS1_tL1, xcLS1_tL1g, xcLS1_tL1_inner, xcLS1_tZtplh, xcLS1_tL1_Eh, xcLS1_tL1_E'h, xcLS1_tL1_Zh,
    xcLS1_tL1_Th, xcLS1_tL1_Znh, xcLS1_tL1_Zn'h, xcLS1_tL1_oA, xcLS1_tL1_oD, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill,
    Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-! ### The station's data is the template's (by definition) -/

theorem xcLS1_tL1_brick_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSinkZAcross1 d M N P =
      sinkAcrossZF d.coevDual (xcLS1_tL1_Z d).eval A (xcLS1_tL1_T d).eval (xcLS1_tL1_Ew d).eval (xcLS1_tL1_E'w d).eval := rfl

theorem xcLS1_tL1_G1_eq (d : TwoDualizableData A) :
    xcLS1_tG1 d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (xcLS1_tZcross A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))) := rfl

theorem xcLS1_tL1_F1_eq (d : TwoDualizableData A) :
    xcLS1_tF1 d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (xcLS1_tZcross' A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))) := rfl

theorem xcLS1_tL1_AIn1_eq (d : TwoDualizableData A) :
    xcLS1_tAIn1w d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (xcLS1_tZAIn₁ A d.dual A (xcLS1_tL1_Zn' d))) := rfl

theorem xcLS1_tL1_AIn0_eq (d : TwoDualizableData A) :
    xcLS1_tAIn0w d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d))) := rfl

theorem xcLS1_tL1gσ_eq (d : TwoDualizableData A) :
    xcLS1_tL1gσ d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (xcLS1_tZtplσ A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))) := rfl

theorem xcLS1_tL1g_erase_eq (d : TwoDualizableData A) :
    (xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d) = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (xcLS1_tZtplE A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))) := rfl

end

end TwoDualizableData

end Cattrace
