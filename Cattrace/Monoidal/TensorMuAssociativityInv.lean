import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The associativity of `tensorμ` with inverted associators

DAG node `lem_tensor_mu_associativity_inv` (G2 worker et, 2026-11-12, split off `def_bimod_external_tensor`
at the G2 lead's review: a generic fact about braided monoidal categories gets a module of its own). Source:
Mathlib's `CategoryTheory.MonoidalCategory.tensor_associativity`
(`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` line 700, the associativity axiom of the monoidal
structure `tensorMonoidal` of the tensor product functor `⊗ : C × C ⥤ C`, whose tensor structure is the
middle-four interchange `tensorμ`, line 605), over a braided monoidal category (DAG leaf
`mathlib_braided_monoidal_category`, `CategoryTheory.BraidedCategory`). Mathlib states the axiom with the
associators forward; this module states the one-line consequence with the associators inverted, which
Mathlib lacks (grep over Mathlib v4.35.0 for `tensor_associativity`, 2026-11-12: only the forward form and
its `_assoc` variant).

## Statement

In a braided monoidal category `C`, for all objects `X₁ X₂ Y₁ Y₂ Z₁ Z₂`,

`((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) ≫ ((α_ X₁ Y₁ Z₁).inv ⊗ₘ (α_ X₂ Y₂ Z₂).inv)
  = (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).inv ≫ (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫ tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂`

as morphisms `(X₁ ⊗ X₂) ⊗ ((Y₁ ⊗ Y₂) ⊗ (Z₁ ⊗ Z₂)) ⟶ ((X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)) ⊗ (Z₁ ⊗ Z₂)`: the two ways of
regrouping three pairs `(Xᵢ, Yᵢ, Zᵢ)` into `(X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)` on the left and `Z₁ ⊗ Z₂` on the right
agree, with the associators of `C` read from right to left.

## Proof

`tensor_associativity` reads `(tensorμ ▷ _) ≫ tensorμ ≫ ((α_ _ _ _).hom ⊗ₘ (α_ _ _ _).hom) =
(α_ _ _ _).hom ≫ (_ ◁ tensorμ) ≫ tensorμ`. Move the outer associator to the other side (`Iso.eq_inv_comp`)
and cancel the inner ones: `((α_ _ _ _).hom ⊗ₘ (α_ _ _ _).hom) ≫ ((α_ _ _ _).inv ⊗ₘ (α_ _ _ _).inv)` is
`(𝟙 ⊗ₘ 𝟙) = 𝟙` by `tensorHom_comp_tensorHom`, `Iso.hom_inv_id` and `id_tensorHom_id`.

## Use

The right-action associativity `Bimod.right_assoc` of the external tensor product of bimodule objects
(`Cattrace.Bimod.externalTensor`, module `Cattrace.Bicategory.Bimod.ExternalTensor`, DAG node
`def_bimod_external_tensor`), which Mathlib states with `(α_ _ _ _).inv`; the other four bimodule axioms use
`tensor_associativity` itself. `@[reassoc]` provides `tensor_associativity_inv_assoc` for rewriting inside
longer composites.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Cattrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Mathlib's `tensor_associativity` (`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` line 700, the
associativity of the monoidal structure of `⊗ : C × C ⥤ C` given by `tensorμ`) with the associators
inverted: whiskering `tensorμ Y₁ Y₂ Z₁ Z₂` on the right of `X₁ ⊗ X₂`, then `tensorμ`, then the inverse
associators `(α_ Xᵢ Yᵢ Zᵢ).inv` on each factor, equals the inverse associator of the three pairs, then
`tensorμ X₁ X₂ Y₁ Y₂` whiskered on the left of `Z₁ ⊗ Z₂`, then `tensorμ`. Proof: `Iso.eq_inv_comp`,
`tensor_associativity`, and the cancellation `(α.hom ⊗ₘ α.hom) ≫ (α.inv ⊗ₘ α.inv) = 𝟙`. DAG node
`lem_tensor_mu_associativity_inv`; needed by `Bimod.right_assoc` of `Cattrace.Bimod.externalTensor`
(`def_bimod_external_tensor`). -/
@[reassoc]
theorem tensor_associativity_inv (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C) :
    ((X₁ ⊗ X₂) ◁ tensorμ Y₁ Y₂ Z₁ Z₂) ≫ tensorμ X₁ X₂ (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) ≫
        ((α_ X₁ Y₁ Z₁).inv ⊗ₘ (α_ X₂ Y₂ Z₂).inv) =
      (α_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂)).inv ≫
        (tensorμ X₁ X₂ Y₁ Y₂ ▷ (Z₁ ⊗ Z₂)) ≫ tensorμ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) Z₁ Z₂ := by
  rw [Iso.eq_inv_comp, ← tensor_associativity_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]

end Cattrace
