import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt

/-! # `XiCoreL_S1Transport.Letter5Words`: letter 5 (`s6^Z`, W shape) — the template instance and the braids facts

G3 worker af404, 2026-10-27. Prefix `xcLS1_t5_`. No `sorry`. The W template `xcLS1_tWtpl` (Shapes_stmt) at letter 5's data
(`Z₁ Z₂ = A A*`, `W = A`, rest `A* A A* A A*`), its ten-strand form, the idle rest's 1-cell and unit constraint, and the four braids
facts against the station's own letter `xcLS1_tL5` (nine letters) at the pair filling, the unit filling, the erase and on the ten
strands — the inputs of the reshaping in `Letter5`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

set_option linter.unusedSimpArgs false


variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Letter 5's rest after `W = A`: `A* A A* A A*`, over `Option B` and over `B`. -/
abbrev xcLS1_t5_Th (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))
abbrev xcLS1_t5_T (d : TwoDualizableData A) : Obj B :=
  (Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))

/-- The W template at letter 5: `Z₁ Z₂ = A A*`, `W = A` (G4's bracketing; the station's letter `xcLS1_tL5` is the hole-word's). -/
abbrev xcLS1_t5_L5g (d : TwoDualizableData A) := xcLS1_tWtpl A d.dual A (xcLS1_t5_Th d)
theorem xcLS1_t5_L5g_proper (d : TwoDualizableData A) : (xcLS1_t5_L5g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_t5_L5g_holes (d : TwoDualizableData A) : (xcLS1_t5_L5g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- The template on the ten strands (the pair's two strands substituted for the hole). -/
abbrev xcLS1_t5_L5gσ (d : TwoDualizableData A) := ((xcLS1_t5_L5g d).subst (xcLS1_tPair d)).fill (unitObj B)
/-- The idle rest's 1-cell and its unit constraint at letter 5. -/
abbrev xcLS1_t5_e (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_t5_Th d)
abbrev xcLS1_t5_ι (d : TwoDualizableData A) : xcLS1_t5_e d ≅ 𝟙 (xcLS1_t5_T d).eval := Obj.homIdIso (unitObj B) (xcLS1_t5_Th d)

/-! ### Braids facts: the template against the station's letter -/

theorem xcLS1_t5_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_t5_L5g d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tL5 d)).braids := by
  simp only [xcLS1_tL5, xcLS1_t5_L5g, xcLS1_tWtpl, xcLS1_t5_Th, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill,
    List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t5_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_t5_L5g d)).braids = (Word.fill (unitObj B) (xcLS1_tL5 d)).braids := by
  simp only [xcLS1_tL5, xcLS1_t5_L5g, xcLS1_tWtpl, xcLS1_t5_Th, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill,
    List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t5_br_erase (d : TwoDualizableData A) :
    ((xcLS1_t5_L5g d).erase (xcLS1_t5_L5g_proper d) (xcLS1_t5_L5g_holes d)).braids =
      ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)).braids := by
  simp only [xcLS1_tL5, xcLS1_t5_L5g, xcLS1_tWtpl, xcLS1_t5_Th, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE,
    Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t5_br_σ (d : TwoDualizableData A) : (xcLS1_t5_L5gσ d).braids = (xcLS1_tL5σ d).braids := by
  simp only [xcLS1_tL5σ, xcLS1_t5_L5gσ, xcLS1_tL5, xcLS1_t5_L5g, xcLS1_tWtpl, xcLS1_t5_Th, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill,
    Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


end
end TwoDualizableData
end Cattrace
