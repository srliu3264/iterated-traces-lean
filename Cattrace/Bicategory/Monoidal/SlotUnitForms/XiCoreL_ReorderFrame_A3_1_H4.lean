import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_F7
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA3Words

/-! # `XiCoreL_ReorderFrame_A3_1_H4`: the inner bridges of `xL_rf_A3_1` (slot positions 62, 63)

G2 worker aed0 for ad64's layer A, 2026-10-27. The braids of the refined hole stations `xL_A3W2`, `xL_A3W1` between the bracketings
are those of the ten-strand stations `xL_rfS62`, `xL_rfS63` (the frame's `xL_rf_br61`/`xL_rf_br64` are the outer two, Bridges2); the
inner bridge `rebr`s of the assembly cancel pairwise (`xL_rf_rebr_cancel`). Braids by the standard simp set with the fill/subst equations. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 62: hole station `xL_A3W2` refined, vs `xL_rfS62`. -/
theorem xL_rfA3_1_br62 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A3W2 d)).braids = (xL_rfS62 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append,
    List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Bridge at slot position 63: hole station `xL_A3W1` refined, vs `xL_rfS63`. -/
theorem xL_rfA3_1_br63 (d : TwoDualizableData A) :
    (xL_rfA3_1_hole d (xL_A3W1 d)).braids = (xL_rfS63 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [xL_rfA3_1_hole, xL_rfA3_1_ref, Word.braids, Word.braidsAux, Obj.strands, Word.fill, Word.subst, Obj.fill, Obj.subst,
    List.append_assoc, List.nil_append,
    List.append_nil]

end TwoDualizableData

end Cattrace
