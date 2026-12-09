import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt

/-! # `XiCoreL_S1Transport.Letter2Words`: letter 2 (`s3^Z`, W shape under the prefix strand `A`) — the template instance and the braids facts

G3 worker af404, 2026-10-27. Prefix `xcLS1_t2_`. No `sorry`. The W template `xcLS1_tWtpl` (Shapes_stmt) at letter 2's data (`Z₁ Z₂ = A* A`,
`W = A`, rest `A* A* A* A`) under the prefix strand `A` (`L2g := whiskerL (atom A) (tpl …)`, G4's bracketing: the brick is `tlComp₂₂ A (…)`),
its ten-strand form, the idle rest's 1-cell and unit constraint, and the four braids facts against the station's own letter `xcLS1_tL2`
(nine letters, each under `whiskerL A`) — the inputs of the reshaping in `Letter2Sq`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

set_option linter.unusedSimpArgs false

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Letter 2's rest after `W = A`: `A* A* A* A`, over `Option B` and over `B`. -/
abbrev xcLS1_t2_Th (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))
abbrev xcLS1_t2_T (d : TwoDualizableData A) : Obj B :=
  (Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))

/-- The W template at letter 2 (`Z₁ Z₂ = A* A`, `W = A`) and the G4-shaped letter: the template under the prefix strand `A`. -/
abbrev xcLS1_t2_inner (d : TwoDualizableData A) := xcLS1_tWtpl d.dual A A (xcLS1_t2_Th d)
abbrev xcLS1_t2_L2g (d : TwoDualizableData A) := Word.whiskerL (Obj.atom (some A)) (xcLS1_t2_inner d)
theorem xcLS1_t2_L2g_proper (d : TwoDualizableData A) : (xcLS1_t2_L2g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_t2_L2g_holes (d : TwoDualizableData A) : (xcLS1_t2_L2g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
theorem xcLS1_t2_inner_proper (d : TwoDualizableData A) : (xcLS1_t2_inner d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_t2_inner_holes (d : TwoDualizableData A) : (xcLS1_t2_inner d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- The G4-shaped letter on the ten strands (the pair's two strands substituted for the hole). -/
abbrev xcLS1_t2_L2gσ (d : TwoDualizableData A) := ((xcLS1_t2_L2g d).subst (xcLS1_tPair d)).fill (unitObj B)
/-- The idle rest's 1-cell and its unit constraint at letter 2. -/
abbrev xcLS1_t2_e (d : TwoDualizableData A) := Obj.hom d.coevDual (xcLS1_t2_Th d)
abbrev xcLS1_t2_ι (d : TwoDualizableData A) : xcLS1_t2_e d ≅ 𝟙 (xcLS1_t2_T d).eval := Obj.homIdIso (unitObj B) (xcLS1_t2_Th d)

/-! ### Braids facts: the G4-shaped letter against the station's letter -/

theorem xcLS1_t2_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_t2_L2g d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tL2 d)).braids := by
  simp only [xcLS1_tL2, xcLS1_t2_L2g, xcLS1_t2_inner, xcLS1_tWtpl, xcLS1_t2_Th, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill,
    List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t2_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_t2_L2g d)).braids = (Word.fill (unitObj B) (xcLS1_tL2 d)).braids := by
  simp only [xcLS1_tL2, xcLS1_t2_L2g, xcLS1_t2_inner, xcLS1_tWtpl, xcLS1_t2_Th, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill,
    List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t2_br_erase (d : TwoDualizableData A) :
    ((xcLS1_t2_L2g d).erase (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)).braids =
      ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)).braids := by
  simp only [xcLS1_tL2, xcLS1_t2_L2g, xcLS1_t2_inner, xcLS1_tWtpl, xcLS1_t2_Th, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE,
    Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t2_br_σ (d : TwoDualizableData A) : (xcLS1_t2_L2gσ d).braids = (xcLS1_tL2σ d).braids := by
  simp only [xcLS1_tL2σ, xcLS1_t2_L2gσ, xcLS1_tL2, xcLS1_t2_L2g, xcLS1_t2_inner, xcLS1_tWtpl, xcLS1_t2_Th, xcLS1_tPair, Word.subst, Obj.subst,
    Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end
end TwoDualizableData
end Cattrace
