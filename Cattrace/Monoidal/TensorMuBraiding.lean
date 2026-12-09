import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding commutes with `tensorμ` in a symmetric monoidal category

DAG node `lem_bimod_tensor_mu_braiding` (G3 hand MS, 2026-11-12, in the split of
`lem_mod_double_category_symmetric_monoidal`; stated by G4). Source: M. Shulman, *Constructing symmetric
monoidal bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`),
Definition 2.9 (7)-(9), lines 471-498 (the braiding of `D₁` and its compatibility with `x`), for `Mod` his
Example 2.10, line 473; the paper (`literature/iterated_traces-src/iterated_traces.tex` line 2377): "They are
all consequences of the corresponding statements for `V`" — this is the statement for `V` that the braiding
of the double category of bimodules needs.

## Statement

In a symmetric monoidal category `C`, for all objects `X₁ X₂ Y₁ Y₂`,

`tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom = ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁`

as morphisms `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₂ ⊗ Y₂) ⊗ (X₁ ⊗ Y₁)`, where `tensorμ X₁ X₂ Y₁ Y₂` swaps the middle
two factors (Mathlib `CategoryTheory.MonoidalCategory.tensorμ`, the tensor structure `μ` of the monoidal
functor `⊗ : C × C ⥤ C`, `tensor_μ`). It is the tensor axiom of a monoidal natural transformation for the
braiding `β : ⊗ ⟶ ⊗ ∘ swap` (the unit axiom being `β_ 𝟙 𝟙 = 𝟙`, `braiding_tensorUnit_left/right`), i.e. the
statement that `⊗ : C × C ⥤ C` is a braided functor; it fails in a merely braided category. Mathlib has the
special cases `SymmetricCategory.tensorμ_braid_swap` (`X₁ = X₂`, `Y₁ = Y₂`) and `MonObj.mul_braiding` (the
identity followed by the multiplications of two monoids), not the general identity (searched 2026-11-12:
`lean_loogle`, `lean_leansearch`, grep over Mathlib v4.35.0).

## Proof (the node's three steps)

1. Decompose the outer braiding by the hexagon identities (`braiding_tensor_left_hom`,
   `braiding_tensor_right_hom`): up to associators, `β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)` is the composite of the four
   elementary crossings `β_ Y₁ X₂` (factors 2,3 of `X₁ Y₁ X₂ Y₂`), `β_ Y₁ Y₂` (3,4), `β_ X₁ X₂` (1,2),
   `β_ X₁ Y₂` (2,3).
2. `tensorμ X₁ X₂ Y₁ Y₂` is the single crossing `β_ X₂ Y₁` of factors 2,3 up to associators, so the left
   side is the composite of five crossings, of which the first two, `β_ X₂ Y₁` then `β_ Y₁ X₂`, act on the
   same two factors and cancel by the symmetry (`SymmetricCategory.symmetry`) — the only use of the symmetry.
3. What remains is `β_ Y₁ Y₂` on factors 3,4 and `β_ X₁ X₂` on factors 1,2, which act on disjoint factors and
   together are `(β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom` (`tensorHom_def`), followed by the crossing `β_ X₁ Y₂` of
   factors 2,3 of `X₂ X₁ Y₂ Y₁`, which with its associators is `tensorμ X₂ X₁ Y₂ Y₁`; the associator
   bookkeeping is Mac Lane coherence (the pentagon lemmas, `associator_naturality`).

The Lean proof is that of `MonObj.mul_braiding` (`Mathlib/CategoryTheory/Monoidal/Mon.lean`) with the
multiplications removed.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace Cattrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the braiding commutes with `tensorμ`: `tensorμ X₁ X₂ Y₁ Y₂` followed by
the braiding of `X₁ ⊗ Y₁` with `X₂ ⊗ Y₂` equals the braidings `β_ X₁ X₂ ⊗ₘ β_ Y₁ Y₂` followed by
`tensorμ X₂ X₁ Y₂ Y₁` (the tensor axiom of the braiding as a monoidal natural transformation `⊗ ⟶ ⊗ ∘ swap`;
DAG node `lem_bimod_tensor_mu_braiding`, Shulman Definition 2.9 (7)-(9) for `V`). The general form of Mathlib's
`SymmetricCategory.tensorμ_braid_swap` and of the core of `MonObj.mul_braiding`. -/
@[reassoc]
theorem tensorμ_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp only [tensorμ, Category.assoc, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight, whisker_assoc, whiskerLeft_comp,
    pentagon_assoc, pentagon_inv_hom_hom_hom_inv_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc]
  slice_lhs 3 4 =>
    -- the one use of the symmetry: `β_ X₂ Y₁` then `β_ Y₁ X₂` on the same two factors cancel
    rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.assoc, pentagon_inv_assoc,
    Iso.hom_inv_id_assoc]
  slice_lhs 1 2 =>
    rw [← associator_inv_naturality_left]
  slice_lhs 2 3 =>
    rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 2 3 =>
    rw [← associator_naturality_right]
  slice_lhs 1 2 =>
    rw [← tensorHom_def]
  simp only [Category.assoc]

end Cattrace
