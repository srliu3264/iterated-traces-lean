import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The triangle identities of the whiskered equivalences `a• ⊗ U_W ⊣ a ⊗ U_W` and `U_X ⊗ a• ⊣ U_X ⊗ a`

Toolkit module for `lem_three_block_openings_eval_link_post_assoc_k2b` ((K2b)'s C3 residual, MS): the companion of DS's
`AssocEquivTriangles`, which has the zigzags of the whiskered equivalences on the `a ⊣ a•` side (unit `whiskerRightEquivUnit (assocUnit X Y Z) W`,
counit `whiskerRightEquivCounit (assocCounit X Y Z) W`, and the `whiskerLeftEquiv` twins). The residual also meets the OTHER adjunction,
`a• ⊣ a` whiskered — `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W` with unit `(whiskerRightEquivCounit (assocCounit X Y Z) W)⁻¹` and counit
`(whiskerRightEquivUnit (assocUnit X Y Z) W)⁻¹` (the cells `c_a⁻¹ ⊗ U_{P⊗V}` of the bottom's counit insertion at `(R', R, P')` against the
`a•`-form of the face `f4`), and `U_X ⊗ a•_{Y,Z,W} ⊣ U_X ⊗ a_{Y,Z,W}` with unit `(whiskerLeftEquivCounit X (assocCounit Y Z W))⁻¹`, counit
`(whiskerLeftEquivUnit X (assocUnit Y Z W))⁻¹`. They are `(tensorRight W).mapAdjunction (assocInvAdj X Y Z)` and
`(tensorLeft X).mapAdjunction (assocInvAdj Y Z W)` (`assocInvAdj_unit`, `assocInvAdj_counit`, `tensorRight_mapAdjunction_unit/counit`,
`Pseudofunctor.mapAdjunction_unit`, `tensorLeft_mapAdjunction_counit`), read off in the letters of the cells so that `rw` finds them:
* `whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left`, `_right`: the two zigzags of `a• ⊗ U_W ⊣ a ⊗ U_W`,
  `c⁻¹ ▷ (a• ⊗ U) ≫ α ≫ (a• ⊗ U) ◁ u⁻¹ = λ ≫ ρ⁻¹` and `(a ⊗ U) ◁ c⁻¹ ≫ α⁻¹ ≫ u⁻¹ ▷ (a ⊗ U) = ρ ≫ λ⁻¹` (with `c`, `u` the whiskered
  counit and unit); `_left_id`, `_right_id`: the same closed by the unitors to `𝟙`;
* `whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left`, `_right`, `_left_id`, `_right_id`: the same for `U_X ⊗ a• ⊣ U_X ⊗ a`.
Orientation: a pair `a• ⊙ a` (whiskered) is closed by the counit `whiskerRightEquivCounit`/`whiskerLeftEquivCounit`, a pair `a ⊙ a•` by the unit
`whiskerRightEquivUnit`/`whiskerLeftEquivUnit` INVERTED — the cells here are those inverses.
BRICKS: `whiskerRightEquiv_assocCounit_inv_assocUnit_inv_{left,right,left_id,right_id}` — zigzags of `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W` in
`whiskerRightEquivCounit⁻¹`/`whiskerRightEquivUnit⁻¹` letters — AssocEquivTrianglesInv (MF) — (K2b) C3 (MS);
`whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_{left,right,left_id,right_id}` — the same for `U_X ⊗ a•_{Y,Z,W} ⊣ U_X ⊗ a_{Y,Z,W}` —
AssocEquivTrianglesInv (MF) — (K2b) C3 (MS).
Binder `MonoidalBicategoryStruct` (as DS's module). No cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory`.
G3 hand MF under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-! ### `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W` -/

/-- **Left zigzag of `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W`**, unit `(whiskerRightEquivCounit (assocCounit X Y Z) W)⁻¹`, counit
`(whiskerRightEquivUnit (assocUnit X Y Z) W)⁻¹` (the adjunction `(tensorRight W).mapAdjunction (assocInvAdj X Y Z)`):
`c⁻¹ ▷ (a• ⊗ U_W) ≫ α ≫ (a• ⊗ U_W) ◁ u⁻¹ = λ ≫ ρ⁻¹`. -/
@[reassoc]
theorem whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left (X Y Z W : B) :
    (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫
        (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫
        (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).inv =
      (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv := by
  have h := Bicategory.Adjunction.left_triangle_explicit (f := assocInv X Y Z ⊗ₘ 𝟙 W) (g := assoc X Y Z ⊗ₘ 𝟙 W)
    ((tensorRight W).mapAdjunction (assocInvAdj X Y Z))
  erw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at h
  rw [assocInvAdj_unit, assocInvAdj_counit] at h
  simpa only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Category.assoc] using h

/-- **Right zigzag of `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W`**: `(a ⊗ U_W) ◁ c⁻¹ ≫ α⁻¹ ≫ u⁻¹ ▷ (a ⊗ U_W) = ρ ≫ λ⁻¹`. -/
@[reassoc]
theorem whiskerRightEquiv_assocCounit_inv_assocUnit_inv_right (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W) =
      (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv := by
  have h := Bicategory.Adjunction.right_triangle_explicit (f := assocInv X Y Z ⊗ₘ 𝟙 W) (g := assoc X Y Z ⊗ₘ 𝟙 W)
    ((tensorRight W).mapAdjunction (assocInvAdj X Y Z))
  erw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at h
  rw [assocInvAdj_unit, assocInvAdj_counit] at h
  simpa only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Category.assoc] using h

/-- The left zigzag of `a• ⊗ U_W ⊣ a ⊗ U_W` closed by the unitors. -/
@[reassoc]
theorem whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left_id (X Y Z W : B) :
    (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫
        (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫
        (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ≫ (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom =
      𝟙 (assocInv X Y Z ⊗ₘ 𝟙 W) := by
  rw [whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- The right zigzag of `a• ⊗ U_W ⊣ a ⊗ U_W` closed by the unitors. -/
@[reassoc]
theorem whiskerRightEquiv_assocCounit_inv_assocUnit_inv_right_id (X Y Z W : B) :
    (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom =
      𝟙 (assoc X Y Z ⊗ₘ 𝟙 W) := by
  rw [whiskerRightEquiv_assocCounit_inv_assocUnit_inv_right_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-! ### `U_X ⊗ a•_{Y,Z,W} ⊣ U_X ⊗ a_{Y,Z,W}` -/

/-- **Left zigzag of `U_X ⊗ a•_{Y,Z,W} ⊣ U_X ⊗ a_{Y,Z,W}`**, unit `(whiskerLeftEquivCounit X (assocCounit Y Z W))⁻¹`, counit
`(whiskerLeftEquivUnit X (assocUnit Y Z W))⁻¹` (the adjunction `(tensorLeft X).mapAdjunction (assocInvAdj Y Z W)`). -/
@[reassoc]
theorem whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left (X Y Z W : B) :
    (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv =
      (λ_ (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assocInv Y Z W)).inv := by
  have h := Bicategory.Adjunction.left_triangle_explicit (f := 𝟙 X ⊗ₘ assocInv Y Z W) (g := 𝟙 X ⊗ₘ assoc Y Z W)
    ((tensorLeft X).mapAdjunction (assocInvAdj Y Z W))
  erw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapAdjunction_counit] at h
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, assocInvAdj_unit, assocInvAdj_counit] at h
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]
  exact h

/-- **Right zigzag of `U_X ⊗ a•_{Y,Z,W} ⊣ U_X ⊗ a_{Y,Z,W}`**. -/
@[reassoc]
theorem whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) =
      (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv := by
  have h := Bicategory.Adjunction.right_triangle_explicit (f := 𝟙 X ⊗ₘ assocInv Y Z W) (g := 𝟙 X ⊗ₘ assoc Y Z W)
    ((tensorLeft X).mapAdjunction (assocInvAdj Y Z W))
  erw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapAdjunction_counit] at h
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, assocInvAdj_unit, assocInvAdj_counit] at h
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]
  exact h

/-- The left zigzag of `U_X ⊗ a• ⊣ U_X ⊗ a` closed by the unitors. -/
@[reassoc]
theorem whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left_id (X Y Z W : B) :
    (λ_ (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ≫ (ρ_ (𝟙 X ⊗ₘ assocInv Y Z W)).hom =
      𝟙 (𝟙 X ⊗ₘ assocInv Y Z W) := by
  rw [whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- The right zigzag of `U_X ⊗ a• ⊣ U_X ⊗ a` closed by the unitors. -/
@[reassoc]
theorem whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right_id (X Y Z W : B) :
    (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom =
      𝟙 (𝟙 X ⊗ₘ assoc Y Z W) := by
  rw [whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

end Cattrace.MonoidalBicategory
