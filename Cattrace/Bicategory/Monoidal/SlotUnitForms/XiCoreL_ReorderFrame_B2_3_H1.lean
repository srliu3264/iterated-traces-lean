import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_F3a
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB2Words

/-! # `XiCoreL_ReorderFrame_B2_3_H1`: the inner bridges of `xL_rf_B2_3` (slot positions 25, 26, 27)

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
/-- Bridge at slot position 25: hole station `xL_B2W9` refined, vs `xL_rfS25`. -/
theorem xL_rfB2_3_br25 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_B2W9 d)).braids = (xL_rfS25 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 26: hole station `xL_B2W10` refined, vs `xL_rfS26`. -/
theorem xL_rfB2_3_br26 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_B2W10 d)).braids = (xL_rfS26 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 27: hole station `xL_B2W11` refined, vs `xL_rfS27`. -/
theorem xL_rfB2_3_br27 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_B2W11 d)).braids = (xL_rfS27 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append, List.append_nil]

end TwoDualizableData

end Cattrace
