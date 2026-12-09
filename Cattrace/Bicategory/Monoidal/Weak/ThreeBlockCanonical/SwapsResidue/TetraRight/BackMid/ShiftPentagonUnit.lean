import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellForms

/-!
# The right tetrahedron T2 of (Σ), region B2: the pair `π(Ez,Ex,Y',Y)`

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/ShiftPentagonUnit` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The first cell of `tetraRightBackMidCells`, `pentShiftRight Ez Ex Y' Y`, meets the cell `pentagonator Ez Ex Y' Y⁻¹` of `rebracketPostA`. The
pair is the unit of `a_{Ex,Y',Y}` under `U_{Ez} ⊗ −`:

* `shift_cell_inv_unit` (plain bicategory): if `S` closed by the counit `ε'` is `π` (`hK`), then `S ; π⁻¹` is the unit `η'` (the right
  zigzag of `(s, s')`, one interchange);
* `pentShiftRight_pentagonator_inv_eq_unit` (four free letters, `[MonoidalBicategoryWeak B]`): the instance, from K5a
  `pentShiftRight_counit_eq_pentagonator` and `whiskerLeftEquiv_assocUnit_assocCounit_right_id`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {O₀ O₁ O₂ O₃ O₄ : C}

/-- A cell `S : u₁ ≫ u₂ ≅ v₁ ≫ v₂ ≫ s'` whose closing by the counit `ε'` of `(s, s')` is `π` (`hK`), followed by `π⁻¹`, is the unit `η'`
behind `u₁ ≫ u₂` (right zigzag `tri` of `(s, s')`, one interchange). -/
theorem shift_cell_inv_unit {u₁ : O₀ ⟶ O₃} {u₂ : O₃ ⟶ O₁} {v₁ : O₀ ⟶ O₄} {v₂ : O₄ ⟶ O₂} {s : O₁ ⟶ O₂} {s' : O₂ ⟶ O₁}
    (S : u₁ ≫ u₂ ≅ v₁ ≫ v₂ ≫ s') (π : u₁ ≫ u₂ ≫ s ≅ v₁ ≫ v₂) (η' : 𝟙 O₁ ≅ s ≫ s') (ε' : s' ≫ s ≅ 𝟙 O₂)
    (hK : (S.hom ▷ s ⊗≫ (v₁ ≫ v₂) ◁ ε'.hom ⊗≫ 𝟙 _ : (u₁ ≫ u₂) ≫ s ⟶ v₁ ≫ v₂) = 𝟙 _ ⊗≫ π.hom ⊗≫ 𝟙 _)
    (tri : (ρ_ s').inv ≫ s' ◁ η'.hom ≫ (α_ s' s s').inv ≫ ε'.hom ▷ s' ≫ (λ_ s').hom = 𝟙 s') :
    (𝟙 _ ⊗≫ S.hom ⊗≫ π.inv ▷ s' ⊗≫ 𝟙 _ : u₁ ≫ u₂ ⟶ (u₁ ≫ u₂ ≫ s) ≫ s') = 𝟙 _ ⊗≫ (u₁ ≫ u₂) ◁ η'.hom ⊗≫ 𝟙 _ := by
  have hS : S.hom = 𝟙 _ ⊗≫ (u₁ ≫ u₂) ◁ η'.hom ⊗≫ π.hom ▷ s' ⊗≫ 𝟙 _ := by
    calc S.hom = S.hom ⊗≫ (v₁ ≫ v₂) ◁ ((ρ_ s').inv ≫ s' ◁ η'.hom ≫ (α_ s' s s').inv ≫ ε'.hom ▷ s' ≫ (λ_ s').hom) ⊗≫ 𝟙 _ := by
          rw [tri]; bicategory
      _ = 𝟙 _ ⊗≫ (S.hom ▷ 𝟙 _ ≫ (v₁ ≫ v₂ ≫ s') ◁ η'.hom) ⊗≫ (v₁ ≫ v₂) ◁ (ε'.hom ▷ s') ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((u₁ ≫ u₂) ◁ η'.hom ≫ S.hom ▷ (s ≫ s')) ⊗≫ (v₁ ≫ v₂) ◁ (ε'.hom ▷ s') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (u₁ ≫ u₂) ◁ η'.hom ⊗≫
            (S.hom ▷ s ⊗≫ (v₁ ≫ v₂) ◁ ε'.hom ⊗≫ 𝟙 _ : (u₁ ≫ u₂) ≫ s ⟶ v₁ ≫ v₂) ▷ s' ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (u₁ ≫ u₂) ◁ η'.hom ⊗≫ (𝟙 _ ⊗≫ π.hom ⊗≫ 𝟙 _ : (u₁ ≫ u₂) ≫ s ⟶ v₁ ≫ v₂) ▷ s' ⊗≫ 𝟙 _ := by
          rw [hK]
      _ = _ := by
          bicategory
  calc _ = 𝟙 _ ⊗≫ (u₁ ≫ u₂) ◁ η'.hom ⊗≫ (π.hom ≫ π.inv) ▷ s' ⊗≫ 𝟙 _ := by
        rw [hS]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (X Y Z W : B)

/-- **The pair `pentShiftRight`, `π⁻¹`.** `pentShiftRight X Y Z W` followed by `pentagonator X Y Z W⁻¹` (in front of `U_X ⊗ a•_{Y,Z,W}`) is the
unit of `a_{Y,Z,W}` under `U_X ⊗ −` behind `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`. -/
theorem pentShiftRight_pentagonator_inv_eq_unit :
    (𝟙 _ ⊗≫ (pentShiftRight X Y Z W).hom ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫ 𝟙 _ :
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⟶
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) =
      𝟙 _ ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ⊗≫ 𝟙 _ :=
  shift_cell_inv_unit (pentShiftRight X Y Z W) (pentagonator X Y Z W) (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (whiskerLeftEquivCounit X (assocCounit Y Z W)) (pentShiftRight_counit_eq_pentagonator X Y Z W)
    (whiskerLeftEquiv_assocUnit_assocCounit_right_id X Y Z W)

end Cattrace.MonoidalBicategory
