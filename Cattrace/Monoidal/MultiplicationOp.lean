import Cattrace.Monoidal.Multiplication

/-!
# The opposite multiplication

DAG node `def_opposite_multiplication`. Let `(φ, φ_2, φ_0, λ, ρ)` be a multiplication on a monoidal
category `(M, ⊗, 1)` (`Cattrace.Multiplication`, node `cheng_gurski_defn_2`). Its *opposite
multiplication* is `φ^op := φ ∘ swap : M × M ⥤ M`, where `swap : M × M ⥤ M × M`, `(A, B) ↦ (B, A)`,
`(f, g) ↦ (g, f)`, is the strict monoidal swap functor of the product monoidal category (node
`mathlib_prod_monoidal_category`; Mathlib's `CategoryTheory.Prod.swap M M` with the monoidal structure
`Cattrace.swapMonoidal` below, identity constraints): `φ^op(A, B) = φ(B, A)`, `φ^op(f, g) = φ(g, f)`,
with tensor constraint `φ^op_{2,(A,B),(A',B')} := φ_{2,(B,A),(B',A')}`, unit constraint
`φ^op_0 := φ_0`, and unit isomorphisms `λ^op := ρ` (components `λ^op_A = ρ_A : φ^op(1, A) = φ(A, 1) ⟶ A`)
and `ρ^op := λ` (components `ρ^op_A = λ_A : φ^op(A, 1) = φ(1, A) ⟶ A`).

Source: the name is the agent's (no document consulted names `φ ∘ swap`); its ingredients are the
multiplication of Joyal–Street, *Braided monoidal categories* (1986), §3, PDF pp. 12-13
(`literature/joyal-street-braided-monoidal-categories-1986/JS1.pdf`) / Cheng–Gurski Definition 2,
and the swap of the product monoidal category (Joyal–Street §3, PDF p. 12). That `φ^op` is again a
multiplication, and that its Joyal–Street braiding is the reverse of that of `φ`, is the node
`lem_opposite_multiplication_braiding`; the first part is what the definition below has to
verify: the two unit isomorphisms exchange their monoidality axioms (P1) and (P2) under the swap,
since `swap ∘ (1, id) = (id, 1)` and `swap ∘ (id, 1) = (1, id)` as strong monoidal functors
(`Prod.sectR (𝟙_ M) M ⋙ CategoryTheory.Prod.swap M M` and `Prod.sectL M (𝟙_ M)` are definitionally equal functors,
and their tensor constraints `(l_1, id)` and `(id, l_1)` are exchanged by the swap).

## Main definitions

* `Cattrace.swapMonoidal`: the strict monoidal structure of `CategoryTheory.Prod.swap M M` (identity constraints;
  `simp` lemmas `swap_ε`, `swap_μ`, `swap_η`, `swap_δ`).
* `Cattrace.Multiplication.op m`: the opposite multiplication, with the `simp` lemmas `op_φ`,
  `op_φ_obj`, `op_φ_map`, `op_lambda_hom_app`, `op_lambda_inv_app`, `op_rho_hom_app`,
  `op_rho_inv_app`, `op_ε`, `op_μ`, `op_η`, `op_δ` giving its data in terms of those of `m`.

## Conventions

As in `Cattrace.Monoidal.Multiplication`: `φ_2 = μ m.φ`, `φ_0 = ε m.φ` (Mathlib's lax names), their
inverses `δ m.φ`, `η m.φ`, `λ_A = m.lambda.hom.app A`, `ρ_A = m.rho.hom.app A`; `(1, id)` is
`Prod.sectR (𝟙_ M) M` and `(id, 1)` is `Prod.sectL M (𝟙_ M)`; composition is diagrammatic.
Mathlib's `M × M` carries two definitionally equal `Category` instances (`uniformProd` and `prod`),
so some rewrites below are `erw`, as in that module.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

section Swap

/-- The swap `(A, B) ↦ (B, A)`, `(f, g) ↦ (g, f)` of the product monoidal category `M × M`
(Mathlib's `CategoryTheory.Prod.swap M M`) as a strict monoidal functor (DAG node `def_opposite_multiplication`;
Joyal–Street §3, PDF p. 12): `swap((A, B) ⊗ (A', B')) = (B ⊗ B', A ⊗ A') = swap(A, B) ⊗ swap(A', B')`
and `swap(1, 1) = (1, 1)` on the nose, so the unit and tensor constraints are identities, and the
axioms hold because the associator and unitors of `M × M` are componentwise and the swap permutes
the components. -/
instance swapMonoidal : (CategoryTheory.Prod.swap M M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by ext <;> simp
      μIso_hom_natural_right := fun _ _ => by ext <;> simp
      associativity := fun _ _ _ => by ext <;> simp
      left_unitality := fun _ => by ext <;> simp
      right_unitality := fun _ => by ext <;> simp }

/-- The unit constraint of the swap is the identity. -/
@[simp] theorem swap_ε : ε (CategoryTheory.Prod.swap M M) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The inverse unit constraint of the swap is the identity. -/
@[simp] theorem swap_η : η (CategoryTheory.Prod.swap M M) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The tensor constraint of the swap at `(X, Y)` is the identity of `(X.2 ⊗ Y.2, X.1 ⊗ Y.1)`. -/
@[simp] theorem swap_μ (X Y : M × M) :
    μ (CategoryTheory.Prod.swap M M) X Y = 𝟙 ((CategoryTheory.Prod.swap M M).obj X ⊗ (CategoryTheory.Prod.swap M M).obj Y) := rfl

/-- The inverse tensor constraint of the swap at `(X, Y)` is the identity. -/
@[simp] theorem swap_δ (X Y : M × M) :
    δ (CategoryTheory.Prod.swap M M) X Y = 𝟙 ((CategoryTheory.Prod.swap M M).obj X ⊗ (CategoryTheory.Prod.swap M M).obj Y) := rfl

end Swap

namespace Multiplication

variable {M} (m : Multiplication M)

/-- (P1) for the opposite multiplication, unit part (DAG node `def_opposite_multiplication`;
`lem_opposite_multiplication_braiding`, step 3): `φ^op_0 ≫ λ^op_1 = id_1`, i.e. `φ_0 ≫ ρ_1 = id_1`,
which is (P2), unit part, for `(φ, ρ)` (`Multiplication.rho_unit`): the unit constraint of the
composite `(1, id) ⋙ swap ⋙ φ` is `φ_0 ≫ φ(swap(id)) ≫ φ(swap(id)) = φ_0`. -/
theorem op_lambda_unit_aux :
    ε (Prod.sectR (𝟙_ M) M ⋙ CategoryTheory.Prod.swap M M ⋙ m.φ) ≫ m.rho.hom.app (𝟙_ M) = ε (𝟭 M) := by
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, sectRUnit_ε, swap_ε,
    Category.assoc]
  erw [Functor.map_id, Category.comp_id, Category.comp_id]
  exact m.rho_unit

/-- (P1) for the opposite multiplication, tensor part (DAG node `def_opposite_multiplication`;
`lem_opposite_multiplication_braiding`, step 3): `φ^op_{2,(1,A),(1,B)} ≫ φ^op(l_1, id) ≫ λ^op_{A⊗B}
= λ^op_A ⊗ λ^op_B`, i.e. `φ_{2,(A,1),(B,1)} ≫ φ(id, l_1) ≫ ρ_{A⊗B} = ρ_A ⊗ ρ_B`, which is (P2),
tensor part, for `(φ, ρ)` (`Multiplication.rho_tensor`): the tensor constraint of the composite
`(1, id) ⋙ swap ⋙ φ` at `(A, B)` is `φ_{2,swap(1,A),swap(1,B)} ≫ φ(swap(id)) ≫ φ(swap(l_1, id))
= φ_{2,(A,1),(B,1)} ≫ φ(id, l_1)`. -/
theorem op_lambda_tensor_aux (A B : M) :
    μ (Prod.sectR (𝟙_ M) M ⋙ CategoryTheory.Prod.swap M M ⋙ m.φ) A B ≫ m.rho.hom.app (A ⊗ B) =
      (m.rho.hom.app A ⊗ₘ m.rho.hom.app B) ≫ μ (𝟭 M) A B := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, sectRUnit_μ, swap_μ,
    Functor.comp_obj, Functor.id_obj, CategoryTheory.Prod.swap_obj, Category.assoc, Category.comp_id]
  erw [Functor.map_id, Category.id_comp, Category.assoc]
  exact m.rho_tensor A B

/-- (P2) for the opposite multiplication, unit part (DAG node `def_opposite_multiplication`;
`lem_opposite_multiplication_braiding`, step 4): `φ^op_0 ≫ ρ^op_1 = id_1`, i.e. `φ_0 ≫ λ_1 = id_1`,
which is (P1), unit part, for `(φ, λ)` (`Multiplication.lambda_unit`). -/
theorem op_rho_unit_aux :
    ε (Prod.sectL M (𝟙_ M) ⋙ CategoryTheory.Prod.swap M M ⋙ m.φ) ≫ m.lambda.hom.app (𝟙_ M) = ε (𝟭 M) := by
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, sectLUnit_ε, swap_ε,
    Category.assoc]
  erw [Functor.map_id, Category.comp_id, Category.comp_id]
  exact m.lambda_unit

/-- (P2) for the opposite multiplication, tensor part (DAG node `def_opposite_multiplication`;
`lem_opposite_multiplication_braiding`, step 4): `φ^op_{2,(A,1),(B,1)} ≫ φ^op(id, l_1) ≫ ρ^op_{A⊗B}
= ρ^op_A ⊗ ρ^op_B`, i.e. `φ_{2,(1,A),(1,B)} ≫ φ(l_1, id) ≫ λ_{A⊗B} = λ_A ⊗ λ_B`, which is (P1),
tensor part, for `(φ, λ)` (`Multiplication.lambda_tensor`). -/
theorem op_rho_tensor_aux (A B : M) :
    μ (Prod.sectL M (𝟙_ M) ⋙ CategoryTheory.Prod.swap M M ⋙ m.φ) A B ≫ m.lambda.hom.app (A ⊗ B) =
      (m.lambda.hom.app A ⊗ₘ m.lambda.hom.app B) ≫ μ (𝟭 M) A B := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, sectLUnit_μ, swap_μ,
    Functor.comp_obj, Functor.id_obj, CategoryTheory.Prod.swap_obj, Category.assoc, Category.comp_id]
  erw [Functor.map_id, Category.id_comp, Category.assoc]
  exact m.lambda_tensor A B

/-- The **opposite multiplication** `φ^op := φ ∘ swap` of a multiplication `m = (φ, φ_2, φ_0, λ, ρ)`
(DAG node `def_opposite_multiplication`; the agent's name, ingredients Joyal–Street 1986 §3,
PDF pp. 12-13): the functor `CategoryTheory.Prod.swap M M ⋙ m.φ`, `(A, B) ↦ φ(B, A)`, `(f, g) ↦ φ(g, f)`, with
the strong monoidal structure of the composite of the strict monoidal swap and `φ` (so
`φ^op_{2,(A,B),(A',B')} = φ_{2,(B,A),(B',A')}` and `φ^op_0 = φ_0`, `op_μ`, `op_ε`), and the unit
isomorphisms `λ^op := ρ` and `ρ^op := λ` (the functors `(1, id) ⋙ swap ⋙ φ` and `(id, 1) ⋙ φ` are
definitionally equal, as are `(id, 1) ⋙ swap ⋙ φ` and `(1, id) ⋙ φ`), whose monoidality (P1), (P2)
for `φ^op` is (P2), (P1) for `φ` (`op_lambda_unit_aux`, `op_lambda_tensor_aux`, `op_rho_unit_aux`,
`op_rho_tensor_aux`). No datum is postponed: all fields are given. -/
def op : Multiplication M where
  φ := CategoryTheory.Prod.swap M M ⋙ m.φ
  lambda := m.rho
  rho := m.lambda
  lambda_monoidal :=
    { unit := m.op_lambda_unit_aux
      tensor := fun A B => m.op_lambda_tensor_aux A B }
  rho_monoidal :=
    { unit := m.op_rho_unit_aux
      tensor := fun A B => m.op_rho_tensor_aux A B }

/-- The functor of the opposite multiplication is `swap ⋙ φ`. -/
@[simp] theorem op_φ : m.op.φ = CategoryTheory.Prod.swap M M ⋙ m.φ := rfl

/-- `φ^op(A, B) = φ(B, A)`. -/
@[simp] theorem op_φ_obj (A B : M) : m.op.φ.obj (A, B) = m.φ.obj (B, A) := rfl

/-- `φ^op(f, g) = φ(g, f)`. -/
@[simp] theorem op_φ_map {X Y : M × M} (f : X ⟶ Y) : m.op.φ.map f = m.φ.map (f.2 ×ₘ f.1) := rfl

/-- `λ^op_A = ρ_A`. -/
@[simp] theorem op_lambda_hom_app (A : M) : m.op.lambda.hom.app A = m.rho.hom.app A := rfl

/-- `(λ^op_A)⁻¹ = ρ_A⁻¹`. -/
@[simp] theorem op_lambda_inv_app (A : M) : m.op.lambda.inv.app A = m.rho.inv.app A := rfl

/-- `ρ^op_A = λ_A`. -/
@[simp] theorem op_rho_hom_app (A : M) : m.op.rho.hom.app A = m.lambda.hom.app A := rfl

/-- `(ρ^op_A)⁻¹ = λ_A⁻¹`. -/
@[simp] theorem op_rho_inv_app (A : M) : m.op.rho.inv.app A = m.lambda.inv.app A := rfl

/-- `φ^op_0 = φ_0`. -/
@[simp] theorem op_ε : ε m.op.φ = ε m.φ := by
  change ε (CategoryTheory.Prod.swap M M ⋙ m.φ) = ε m.φ
  erw [Functor.LaxMonoidal.comp_ε, swap_ε, Functor.map_id, Category.comp_id]

/-- `φ^op_{2,(A,B),(A',B')} = φ_{2,(B,A),(B',A')}`. -/
@[simp] theorem op_μ (A B A' B' : M) : μ m.op.φ (A, B) (A', B') = μ m.φ (B, A) (B', A') := by
  change μ (CategoryTheory.Prod.swap M M ⋙ m.φ) (A, B) (A', B') = μ m.φ (B, A) (B', A')
  erw [Functor.LaxMonoidal.comp_μ, swap_μ, Functor.map_id, Category.comp_id]
  rfl

/-- `(φ^op_0)⁻¹ = φ_0⁻¹`. -/
@[simp] theorem op_η : η m.op.φ = η m.φ := by
  change η (CategoryTheory.Prod.swap M M ⋙ m.φ) = η m.φ
  erw [Functor.OplaxMonoidal.comp_η, swap_η, Functor.map_id, Category.id_comp]

/-- `(φ^op_{2,(A,B),(A',B')})⁻¹ = (φ_{2,(B,A),(B',A')})⁻¹`. -/
@[simp] theorem op_δ (A B A' B' : M) : δ m.op.φ (A, B) (A', B') = δ m.φ (B, A) (B', A') := by
  change δ (CategoryTheory.Prod.swap M M ⋙ m.φ) (A, B) (A', B') = δ m.φ (B, A) (B', A')
  erw [Functor.OplaxMonoidal.comp_δ, swap_δ, Functor.map_id, Category.id_comp]
  rfl

end Multiplication

end Cattrace
