import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_F9
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA2Words

/-! # `XiCoreL_ReorderFrame_A2_2_H1`: the inner bridges of `xL_rf_A2_2` (slot positions 73, 74, 75)

G2 worker aed0 (layer A), 2026-10-27; emitted by `gen_layerA.py` (recipe of the `xL_rf_A3_1` delivery). The braids of the refined hole
stations between the bracketings are those of the ten-strand stations `xL_rfS<i>` (the outer two bridges are the frame's `xL_rf_br<a>`);
the inner bridge `rebr`s cancel pairwise in the assembly (`xL_rf_rebr_cancel`). Standard braids simp with the fill/subst equations. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 73: hole station `xL_A2W7` refined, vs `xL_rfS73`. -/
theorem xL_rfA2_2_br73 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A2W7 d)).braids = (xL_rfS73 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 74: hole station `xL_A2W6` refined, vs `xL_rfS74`. -/
theorem xL_rfA2_2_br74 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A2W6 d)).braids = (xL_rfS74 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 75: hole station `xL_A2W5` refined, vs `xL_rfS75`. -/
theorem xL_rfA2_2_br75 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A2W5 d)).braids = (xL_rfS75 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

end TwoDualizableData

end Cattrace
