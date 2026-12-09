import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The triangle identities of the associator's adjoint equivalence, in `assocUnit`/`assocCounit` letters

Toolkit module for `lem_three_block_openings_eval_link_post_assoc_k2` ((K2)'s normal forms, MS: the π-letter normal forms of `κ_mid` and
`κ_bot` meet through `pentagonInvPair_associahedron` and the zigzags of `a ⊣ a•`). The adjoint equivalence `a_{X,Y,Z} ⊣ a•_{X,Y,Z}` is
packaged as `assocAdj X Y Z` (unit `assocUnit`, counit `assocCounit`: `assocAdj_unit`, `assocAdj_counit`) and `a• ⊣ a` as `assocInvAdj X Y Z`
(unit `assocCounit⁻¹`, counit `assocUnit⁻¹`); the explicit triangle identities of any adjunction are `Bicategory.Adjunction.left_triangle_explicit`,
`right_triangle_explicit`, `leftUnitor_inv_left_triangle`, `rightUnitor_inv_right_triangle` (AdjunctionTriangle). Here they are read off in
the letters of the cells (`assocUnit X Y Z`, `assocCounit X Y Z`, their inverses) so that `rw` finds them in an unfolded pasting:
* `assocUnit_assocCounit_left`, `assocUnit_assocCounit_right`: the two zigzags of `a ⊣ a•`, `u ▷ a ≫ α ≫ a ◁ c = λ ≫ ρ⁻¹` and
  `a• ◁ u ≫ α⁻¹ ≫ c ▷ a• = ρ ≫ λ⁻¹`; `assocUnit_assocCounit_left_id`, `_right_id`: the same closed by the unitors to `𝟙`;
* `assocCounit_inv_assocUnit_inv_right`, `_left_id`, `_right_id`: the zigzags of `a• ⊣ a` (`a ◁ c⁻¹ ≫ α⁻¹ ≫ u⁻¹ ▷ a = ρ ≫ λ⁻¹`, and the
  two closed forms); its left zigzag `c⁻¹ ▷ a• ≫ α ≫ a• ◁ u⁻¹ = λ ≫ ρ⁻¹` is LANDED as `SlotUnitForms.EnclosedCore.assocCounit_inv_assocUnit_inv`
  (not restated here);
* `whiskerRightEquiv_assocUnit_assocCounit_left`, `_right`, `_left_id`, `_right_id`: the zigzags of the whiskered equivalence
  `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W` with unit `whiskerRightEquivUnit (assocUnit X Y Z) W` and counit `whiskerRightEquivCounit (assocCounit X Y Z) W`
  (the cells of `pentVar₁`, `pentVar₂Mirror`), from `(tensorRight W).mapAdjunction (assocAdj X Y Z)`;
* `whiskerLeftEquiv_assocUnit_assocCounit_left`, `_right`, `_left_id`, `_right_id`: the same for `U_X ⊗ a_{Y,Z,W} ⊣ U_X ⊗ a•_{Y,Z,W}` with
  `whiskerLeftEquivUnit X (assocUnit Y Z W)`, `whiskerLeftEquivCounit X (assocCounit Y Z W)` (the cells of `pentVar₂`), from `(tensorLeft X).mapAdjunction`.
Binder `MonoidalBicategoryStruct` (the adjoint equivalence is part of the structure; every weak class extends it). No cast, no `sorry`.
Namespace `Cattrace.MonoidalBicategory`. G3 hand DS under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **Left zigzag of `a ⊣ a•`**: `u_a ▷ a ≫ α ≫ a ◁ c_a = λ_a ≫ ρ_a⁻¹` (`left_triangle_explicit` of `assocAdj`). -/
@[reassoc]
theorem assocUnit_assocCounit_left (X Y Z : B) :
    (assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫
        assoc X Y Z ◁ (assocCounit X Y Z).hom =
      (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv := by
  have h := (assocAdj X Y Z).left_triangle_explicit
  rwa [assocAdj_unit, assocAdj_counit] at h

/-- **Right zigzag of `a ⊣ a•`**: `a• ◁ u_a ≫ α⁻¹ ≫ c_a ▷ a• = ρ_{a•} ≫ λ_{a•}⁻¹` (`right_triangle_explicit` of `assocAdj`). -/
@[reassoc]
theorem assocUnit_assocCounit_right (X Y Z : B) :
    assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z)).inv ≫
        (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv := by
  have h := (assocAdj X Y Z).right_triangle_explicit
  rwa [assocAdj_unit, assocAdj_counit] at h

/-- The left zigzag of `a ⊣ a•` closed by the unitors: `λ⁻¹ ≫ u_a ▷ a ≫ α ≫ a ◁ c_a ≫ ρ = 𝟙 a` (`leftUnitor_inv_left_triangle`). -/
@[reassoc]
theorem assocUnit_assocCounit_left_id (X Y Z : B) :
    (λ_ (assoc X Y Z)).inv ≫ (assocUnit X Y Z).hom ▷ assoc X Y Z ≫
        (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom ≫
        (ρ_ (assoc X Y Z)).hom =
      𝟙 (assoc X Y Z) := by
  have h := (assocAdj X Y Z).leftUnitor_inv_left_triangle
  rwa [assocAdj_unit, assocAdj_counit] at h

/-- The right zigzag of `a ⊣ a•` closed by the unitors: `ρ⁻¹ ≫ a• ◁ u_a ≫ α⁻¹ ≫ c_a ▷ a• ≫ λ = 𝟙 a•` (`rightUnitor_inv_right_triangle`). -/
@[reassoc]
theorem assocUnit_assocCounit_right_id (X Y Z : B) :
    (ρ_ (assocInv X Y Z)).inv ≫ assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z)).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z ≫
        (λ_ (assocInv X Y Z)).hom =
      𝟙 (assocInv X Y Z) := by
  have h := (assocAdj X Y Z).rightUnitor_inv_right_triangle
  rwa [assocAdj_unit, assocAdj_counit] at h

/-- **Right zigzag of `a• ⊣ a`**: `a ◁ c_a⁻¹ ≫ α⁻¹ ≫ u_a⁻¹ ▷ a = ρ_a ≫ λ_a⁻¹` (`right_triangle_explicit` of `assocInvAdj`). -/
@[reassoc]
theorem assocCounit_inv_assocUnit_inv_right (X Y Z : B) :
    assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).inv ≫
        (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
  have h := (assocInvAdj X Y Z).right_triangle_explicit
  rwa [assocInvAdj_unit, assocInvAdj_counit] at h

/-- The left zigzag of `a• ⊣ a` closed by the unitors: `λ⁻¹ ≫ c_a⁻¹ ▷ a• ≫ α ≫ a• ◁ u_a⁻¹ ≫ ρ = 𝟙 a•`. -/
@[reassoc]
theorem assocCounit_inv_assocUnit_inv_left_id (X Y Z : B) :
    (λ_ (assocInv X Y Z)).inv ≫ (assocCounit X Y Z).inv ▷ assocInv X Y Z ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z)).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv ≫
        (ρ_ (assocInv X Y Z)).hom =
      𝟙 (assocInv X Y Z) := by
  have h := (assocInvAdj X Y Z).leftUnitor_inv_left_triangle
  rwa [assocInvAdj_unit, assocInvAdj_counit] at h

/-- The right zigzag of `a• ⊣ a` closed by the unitors: `ρ⁻¹ ≫ a ◁ c_a⁻¹ ≫ α⁻¹ ≫ u_a⁻¹ ▷ a ≫ λ = 𝟙 a`. -/
@[reassoc]
theorem assocCounit_inv_assocUnit_inv_right_id (X Y Z : B) :
    (ρ_ (assoc X Y Z)).inv ≫ assoc X Y Z ◁ (assocCounit X Y Z).inv ≫
        (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z ≫
        (λ_ (assoc X Y Z)).hom =
      𝟙 (assoc X Y Z) := by
  have h := (assocInvAdj X Y Z).rightUnitor_inv_right_triangle
  rwa [assocInvAdj_unit, assocInvAdj_counit] at h

/-! ### The whiskered equivalences `a ⊗ U_W` and `U_X ⊗ a` -/

/-- **Left zigzag of `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W`**, unit `whiskerRightEquivUnit (assocUnit X Y Z) W`, counit
`whiskerRightEquivCounit (assocCounit X Y Z) W` (the adjunction `(tensorRight W).mapAdjunction (assocAdj X Y Z)`). -/
@[reassoc]
theorem whiskerRightEquiv_assocUnit_assocCounit_left (X Y Z W : B) :
    (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom =
      (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv := by
  have h := Bicategory.Adjunction.left_triangle_explicit (f := assoc X Y Z ⊗ₘ 𝟙 W) (g := assocInv X Y Z ⊗ₘ 𝟙 W)
    ((tensorRight W).mapAdjunction (assocAdj X Y Z))
  erw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at h
  rw [assocAdj_unit, assocAdj_counit] at h
  simpa only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom] using h

/-- **Right zigzag of `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W`**. -/
@[reassoc]
theorem whiskerRightEquiv_assocUnit_assocCounit_right (X Y Z W : B) :
    (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ≫
        (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) =
      (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv := by
  have h := Bicategory.Adjunction.right_triangle_explicit (f := assoc X Y Z ⊗ₘ 𝟙 W) (g := assocInv X Y Z ⊗ₘ 𝟙 W)
    ((tensorRight W).mapAdjunction (assocAdj X Y Z))
  erw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at h
  rw [assocAdj_unit, assocAdj_counit] at h
  simpa only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom] using h

/-- The left zigzag of `a ⊗ U_W ⊣ a• ⊗ U_W` closed by the unitors. -/
@[reassoc]
theorem whiskerRightEquiv_assocUnit_assocCounit_left_id (X Y Z W : B) :
    (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ≫ (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom =
      𝟙 (assoc X Y Z ⊗ₘ 𝟙 W) := by
  rw [whiskerRightEquiv_assocUnit_assocCounit_left_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- The right zigzag of `a ⊗ U_W ⊣ a• ⊗ U_W` closed by the unitors. -/
@[reassoc]
theorem whiskerRightEquiv_assocUnit_assocCounit_right_id (X Y Z W : B) :
    (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ≫
        (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom =
      𝟙 (assocInv X Y Z ⊗ₘ 𝟙 W) := by
  rw [whiskerRightEquiv_assocUnit_assocCounit_right_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- **Left zigzag of `U_X ⊗ a_{Y,Z,W} ⊣ U_X ⊗ a•_{Y,Z,W}`**, unit `whiskerLeftEquivUnit X (assocUnit Y Z W)`, counit
`whiskerLeftEquivCounit X (assocCounit Y Z W)` (the adjunction `(tensorLeft X).mapAdjunction (assocAdj Y Z W)`). -/
@[reassoc]
theorem whiskerLeftEquiv_assocUnit_assocCounit_left (X Y Z W : B) :
    (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom =
      (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv := by
  have h := Bicategory.Adjunction.left_triangle_explicit (f := 𝟙 X ⊗ₘ assoc Y Z W) (g := 𝟙 X ⊗ₘ assocInv Y Z W)
    ((tensorLeft X).mapAdjunction (assocAdj Y Z W))
  erw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapAdjunction_counit] at h
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, assocAdj_unit, assocAdj_counit] at h
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h

/-- **Right zigzag of `U_X ⊗ a_{Y,Z,W} ⊣ U_X ⊗ a•_{Y,Z,W}`**. -/
@[reassoc]
theorem whiskerLeftEquiv_assocUnit_assocCounit_right (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ≫
        (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z W) =
      (ρ_ (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫ (λ_ (𝟙 X ⊗ₘ assocInv Y Z W)).inv := by
  have h := Bicategory.Adjunction.right_triangle_explicit (f := 𝟙 X ⊗ₘ assoc Y Z W) (g := 𝟙 X ⊗ₘ assocInv Y Z W)
    ((tensorLeft X).mapAdjunction (assocAdj Y Z W))
  erw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapAdjunction_counit] at h
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, assocAdj_unit, assocAdj_counit] at h
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h

/-- The left zigzag of `U_X ⊗ a ⊣ U_X ⊗ a•` closed by the unitors. -/
@[reassoc]
theorem whiskerLeftEquiv_assocUnit_assocCounit_left_id (X Y Z W : B) :
    (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom =
      𝟙 (𝟙 X ⊗ₘ assoc Y Z W) := by
  rw [whiskerLeftEquiv_assocUnit_assocCounit_left_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- The right zigzag of `U_X ⊗ a ⊣ U_X ⊗ a•` closed by the unitors. -/
@[reassoc]
theorem whiskerLeftEquiv_assocUnit_assocCounit_right_id (X Y Z W : B) :
    (ρ_ (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ≫
        (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ (λ_ (𝟙 X ⊗ₘ assocInv Y Z W)).hom =
      𝟙 (𝟙 X ⊗ₘ assocInv Y Z W) := by
  rw [whiskerLeftEquiv_assocUnit_assocCounit_right_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

end Cattrace.MonoidalBicategory
