import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# The composite law of `blockInterchange` in its SECOND argument, inverse form (brick for the mirrors of hb's bottom-cut chain)

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su). The mirror of the first-argument law
`BlockInterchangeCompFirst.blockInterchange_comp_hom u v G` is, since `blockInterchange f g ↦ (blockInterchange g f).symm`, the second-argument law
in INVERSE form: `(blockInterchange G (u ⊙ v))⁻¹` as the pasting of `(blockInterchange G u)⁻¹`, `(blockInterchange G v)⁻¹` with the tensorators
`tensorLeftComp Y u v`, `tensorLeftComp Y' u v` — the statement is the token mirror of hb's lemma's, the proof the inverse of `blockInterchange_comp_right`
(`BlockInterchangeComp`), as su's `blockInterchange_comp_left_inv` (SortBotLevelsCoevExtractEqMirror) is of `blockInterchange_comp_hom`.
PREPARED 2026-11-14 for the batch after G1's green.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The inverse form of `blockInterchange_comp_right`: `(blockInterchange G (u ≫ v)).inv` as the pasting of the inverse cells at `u` and at `v`
with the tensorators `tensorLeftComp Y u v` between (the mirror of `blockInterchange_comp_hom u v G`). -/
theorem blockInterchange_comp_right_inv {X X' X'' Y Y' : B} (G : Y ⟶ Y') (u : X ⟶ X') (v : X' ⟶ X'') :
    (blockInterchange G (u ≫ v)).inv =
      (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u v).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange G u).inv ▷ (𝟙 Y' ⊗ₘ v) ≫ (α_ _ _ _).hom ≫
        (𝟙 Y ⊗ₘ u) ◁ (blockInterchange G v).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp Y u v).hom ▷ (G ⊗ₘ 𝟙 X'') := by
  rw [← cancel_epi (blockInterchange G (u ≫ v)).hom, Iso.hom_inv_id, blockInterchange_comp_right]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, hom_inv_whiskerRight,
    whiskerLeft_inv_hom, inv_hom_whiskerRight, Category.comp_id]

end Cattrace.MonoidalBicategory
