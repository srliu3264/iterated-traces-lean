import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# A cell on the passenger's route: from the cube of the cell to its naturality for the passenger (abstract, any bicategory)

Two theorems over an ARBITRARY bicategory, proved, no `sorry` (proved by SHEAF G4 hand PS, 2026-12-02). Companion of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross`: `Passenger.passCross_cell` takes, for a cell `κ : a ⊙ n ≅ n' ⊙ a'` of
two letters ON the passenger's route, the NATURALITY of `κ` for the passenger, `(squarePaste x_a x_n) ; z₀ ◁ κ = κ ▷ z ;
(squarePaste x_{n'} x_{a'})`. The library states the same fact as a CUBE: an equation between the two three-face paths of the cube
whose six faces are `κ` (twice) and the four crossings. The two shapes in which the landed cubes come:

* `passNat_of_cube_front`: the cube read from the word `z₀ ⊙ a ⊙ n` (passenger in FRONT) to `n' ⊙ a' ⊙ z` (passenger behind) — the
  shape of `Cattrace.MonoidalBicategory.k8Gen_cube`;
* `passNat_of_cube_mid`: the cube read from `a ⊙ z₁ ⊙ n` to `n' ⊙ z_w ⊙ a'` (passenger in the MIDDLE on both sides) — the shape of
  `Cattrace.MonoidalBicategory.k16LiftCell_cube`.

**Proof.** Both are the cube with two of its faces inverted: cancellation of an isomorphism with its inverse and coherence.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Naturality of a route cell for the passenger, from its cube read with the passenger in front.** -/
theorem passNat_of_cube_front {V₀ V₁ W₀ W₁ : C} {a : V₀ ⟶ V₁} {n : V₁ ⟶ W₁} {n' : V₀ ⟶ W₀} {a' : W₀ ⟶ W₁}
    {z₀ : V₀ ⟶ V₀} {z₁ : V₁ ⟶ V₁} {zw : W₀ ⟶ W₀} {z : W₁ ⟶ W₁}
    (κ : a ≫ n ≅ n' ≫ a') (xa : a ≫ z₁ ≅ z₀ ≫ a) (xn : n ≫ z ≅ z₁ ≫ n) (xn' : n' ≫ zw ≅ z₀ ≫ n') (xa' : a' ≫ z ≅ zw ≫ a')
    (h : 𝟙 (z₀ ≫ a ≫ n) ⊗≫ xa.inv ▷ n ⊗≫ a ◁ xn.inv ⊗≫ κ.hom ▷ z ⊗≫ 𝟙 (n' ≫ a' ≫ z) =
      𝟙 (z₀ ≫ a ≫ n) ⊗≫ z₀ ◁ κ.hom ⊗≫ xn'.inv ▷ a' ⊗≫ n' ◁ xa'.inv ⊗≫ 𝟙 (n' ≫ a' ≫ z)) :
    (squarePaste xa xn).hom ≫ z₀ ◁ κ.hom = κ.hom ▷ z ≫ (squarePaste xn' xa').hom := by
  have e1 : (squarePaste xn' xa').inv =
      (α_ z₀ n' a').inv ≫ xn'.inv ▷ a' ≫ (α_ n' zw a').hom ≫ n' ◁ xa'.inv ≫ (α_ n' a' z).inv := by
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  have e2 : (squarePaste xa xn).inv =
      (α_ z₀ a n).inv ≫ xa.inv ▷ n ≫ (α_ a z₁ n).hom ≫ a ◁ xn.inv ≫ (α_ a n z).inv := by
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  have key : z₀ ◁ κ.hom ≫ (squarePaste xn' xa').inv = (squarePaste xa xn).inv ≫ κ.hom ▷ z := by
    rw [e1, e2]
    calc _ = (𝟙 (z₀ ≫ a ≫ n) ⊗≫ z₀ ◁ κ.hom ⊗≫ xn'.inv ▷ a' ⊗≫ n' ◁ xa'.inv ⊗≫ 𝟙 (n' ≫ a' ≫ z)) ≫ (α_ n' a' z).inv := by
          bicategory
      _ = (𝟙 (z₀ ≫ a ≫ n) ⊗≫ xa.inv ▷ n ⊗≫ a ◁ xn.inv ⊗≫ κ.hom ▷ z ⊗≫ 𝟙 (n' ≫ a' ≫ z)) ≫ (α_ n' a' z).inv := by
          rw [h]
      _ = _ := by
          bicategory
  rw [← cancel_mono (squarePaste xn' xa').inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, key,
    Iso.hom_inv_id_assoc]

/-- **Naturality of a route cell for the passenger, from its cube read with the passenger in the middle.** -/
theorem passNat_of_cube_mid {V₀ V₁ W₀ W₁ : C} {a : V₀ ⟶ V₁} {n : V₁ ⟶ W₁} {n' : V₀ ⟶ W₀} {a' : W₀ ⟶ W₁}
    {z₀ : V₀ ⟶ V₀} {z₁ : V₁ ⟶ V₁} {zw : W₀ ⟶ W₀} {z : W₁ ⟶ W₁}
    (κ : a ≫ n ≅ n' ≫ a') (xa : a ≫ z₁ ≅ z₀ ≫ a) (xn : n ≫ z ≅ z₁ ≫ n) (xn' : n' ≫ zw ≅ z₀ ≫ n') (xa' : a' ≫ z ≅ zw ≫ a')
    (h : 𝟙 (a ≫ z₁ ≫ n) ⊗≫ xa.hom ▷ n ⊗≫ z₀ ◁ κ.hom ⊗≫ xn'.inv ▷ a' ⊗≫ 𝟙 (n' ≫ zw ≫ a') =
      𝟙 (a ≫ z₁ ≫ n) ⊗≫ a ◁ xn.inv ⊗≫ κ.hom ▷ z ⊗≫ n' ◁ xa'.hom ⊗≫ 𝟙 (n' ≫ zw ≫ a')) :
    (squarePaste xa xn).hom ≫ z₀ ◁ κ.hom = κ.hom ▷ z ≫ (squarePaste xn' xa').hom := by
  have h2 : (𝟙 (a ≫ z₁ ≫ n) ⊗≫ xa.hom ▷ n ⊗≫ z₀ ◁ κ.hom ⊗≫ 𝟙 ((z₀ ≫ n') ≫ a')) ≫ xn'.inv ▷ a' =
      a ◁ xn.inv ≫ (𝟙 (a ≫ n ≫ z) ⊗≫ κ.hom ▷ z ⊗≫ n' ◁ xa'.hom ⊗≫ 𝟙 ((n' ≫ zw) ≫ a')) := by
    calc _ = (𝟙 (a ≫ z₁ ≫ n) ⊗≫ xa.hom ▷ n ⊗≫ z₀ ◁ κ.hom ⊗≫ xn'.inv ▷ a' ⊗≫ 𝟙 (n' ≫ zw ≫ a')) ≫ (α_ n' zw a').inv := by
          bicategory
      _ = (𝟙 (a ≫ z₁ ≫ n) ⊗≫ a ◁ xn.inv ⊗≫ κ.hom ▷ z ⊗≫ n' ◁ xa'.hom ⊗≫ 𝟙 (n' ≫ zw ≫ a')) ≫ (α_ n' zw a').inv := by
          rw [h]
      _ = _ := by
          bicategory
  have h3 : a ◁ xn.hom ≫ (𝟙 (a ≫ z₁ ≫ n) ⊗≫ xa.hom ▷ n ⊗≫ z₀ ◁ κ.hom ⊗≫ 𝟙 ((z₀ ≫ n') ≫ a')) =
      (𝟙 (a ≫ n ≫ z) ⊗≫ κ.hom ▷ z ⊗≫ n' ◁ xa'.hom ⊗≫ 𝟙 ((n' ≫ zw) ≫ a')) ≫ xn'.hom ▷ a' := by
    rw [← cancel_mono (xn'.inv ▷ a'), Category.assoc, h2, whiskerLeft_hom_inv_assoc, Category.assoc, hom_inv_whiskerRight,
      Category.comp_id]
  simp only [squarePaste_hom]
  calc _ = 𝟙 _ ⊗≫ (a ◁ xn.hom ≫ (𝟙 (a ≫ z₁ ≫ n) ⊗≫ xa.hom ▷ n ⊗≫ z₀ ◁ κ.hom ⊗≫ 𝟙 ((z₀ ≫ n') ≫ a'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 (a ≫ n ≫ z) ⊗≫ κ.hom ▷ z ⊗≫ n' ◁ xa'.hom ⊗≫ 𝟙 ((n' ≫ zw) ≫ a')) ≫ xn'.hom ▷ a') ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = _ := by
        bicategory

end Cattrace.Passenger
