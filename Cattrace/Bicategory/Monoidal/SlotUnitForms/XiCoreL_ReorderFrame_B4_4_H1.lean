import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3

import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB4Words

/-! # `XiCoreL_ReorderFrame_B4_4_H1`: the inner bridges of `xL_rf_B4_4` (slot positions )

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

end TwoDualizableData

end Cattrace
