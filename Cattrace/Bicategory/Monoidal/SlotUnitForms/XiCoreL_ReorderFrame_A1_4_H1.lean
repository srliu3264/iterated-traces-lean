import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_F10
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA1Words

/-! # `XiCoreL_ReorderFrame_A1_4_H1`: the inner bridges of `xL_rf_A1_4` (slot positions 81, 82, 83)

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
/-- Bridge at slot position 81: hole station `xL_A1W15` refined, vs `xL_rfS81`. -/
theorem xL_rfA1_4_br81 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A1W15 d)).braids = (xL_rfS81 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 82: hole station `xL_A1W14` refined, vs `xL_rfS82`. -/
theorem xL_rfA1_4_br82 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A1W14 d)).braids = (xL_rfS82 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 83: hole station `xL_A1W13` refined, vs `xL_rfS83`. -/
theorem xL_rfA1_4_br83 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A1W13 d)).braids = (xL_rfS83 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

end TwoDualizableData

end Cattrace
