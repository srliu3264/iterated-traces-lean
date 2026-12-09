import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Inserting a 1-cell equivalent to the identity on one side and removing it on the other

For `e : f ≅ 𝟙 a` in a bicategory, inserting `f` by `e⁻¹` to the left of a composite `f ≫ g` and removing the original `f` by
`e` is the identity (`insertRemove`): the interchange law, the naturality of the unitors and `λ_{U} = ρ_{U}`. Used by the
bridges of `lem_left_composite_eq_3_fold_twisting` (the slot's `T_A` inserted by `twistTRemove⁻¹` and the carried `T_A`
removed) and by its right twin.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B]

/-- For `e : f ≅ 𝟙 a`: inserting `f` by `e⁻¹` on the left and removing the original `f` by `e` on the right is the identity
(the interchange law, the naturality of the unitors and `λ_{U} = ρ_{U}`). -/
theorem insertRemove_core {a : B} {f : a ⟶ a} (e : f ≅ 𝟙 a) :
    (λ_ f).inv ≫ e.inv ▷ f ≫ f ◁ e.hom ≫ (ρ_ f).hom = 𝟙 f := by
  rw [← Category.assoc (e.inv ▷ f), ← whisker_exchange, Category.assoc, rightUnitor_naturality,
    ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, ← unitors_equal, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

/-- `insertRemove_core` on a composite `f ≫ g`: `f` inserted before it by `e⁻¹`, the second `f` removed by `e`. -/
theorem insertRemove {a b : B} {f : a ⟶ a} (e : f ≅ 𝟙 a) (g : a ⟶ b) :
    (λ_ (f ≫ g)).inv ≫ e.inv ▷ (f ≫ g) ≫ f ◁ (e.hom ▷ g) ≫ f ◁ (λ_ g).hom = 𝟙 (f ≫ g) := by
  calc _ = ((λ_ f).inv ≫ e.inv ▷ f ≫ f ◁ e.hom ≫ (ρ_ f).hom) ▷ g := by bicategory
    _ = 𝟙 (f ≫ g) := by rw [insertRemove_core, id_whiskerRight]

end Cattrace
