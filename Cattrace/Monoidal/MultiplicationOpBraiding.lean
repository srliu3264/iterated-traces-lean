import Cattrace.Monoidal.MultiplicationOp
import Cattrace.Monoidal.MultiplicationBraiding

/-!
# The Joyal–Street braiding of the opposite multiplication is the reverse braiding

DAG node `lem_opposite_multiplication_braiding`. Let `(φ, φ_2, φ_0, λ, ρ)` be a multiplication on a
monoidal category `(M, ⊗, 1, a, l, r)` (`Cattrace.Multiplication`, node `cheng_gurski_defn_2`) and
`(φ^op, φ^op_2, φ^op_0, λ^op, ρ^op)` its opposite, `φ^op = φ ∘ swap`, `λ^op = ρ`, `ρ^op = λ`
(`Cattrace.Multiplication.op`, node `def_opposite_multiplication`). The node states:

* (i) `φ^op` is again a multiplication on `M`. This is the construction `Cattrace.Multiplication.op`
  itself: G3's module `Cattrace.Monoidal.MultiplicationOp` builds `m.op : Multiplication M` with all
  its proof fields proved (`op_lambda_unit_aux`, `op_lambda_tensor_aux`, `op_rho_unit_aux`,
  `op_rho_tensor_aux`, which are steps 2-5 of the node: the strong monoidal structure of the
  composite of the strict monoidal swap with `φ`, and the exchange of the axioms (P1) and (P2) of
  `λ`, `ρ` under the swap). Nothing is restated here.
* (ii) the Joyal–Street braiding (`Cattrace.Multiplication.jsBraiding`, node `joyal_street_prop_3`)
  of `φ^op` is the reverse of that of `φ`: `c^{φ^op}_{A,B} = (c^φ_{B,A})⁻¹ : A ⊗ B ⟶ B ⊗ A`. This is
  `Cattrace.Multiplication.op_jsBraiding` below, proved from the node's proof (steps 6-8), which
  its docstring carries; `op_jsBraidingIso` is the same equation between isomorphisms, and
  `op_jsBraiding_comp_jsBraiding`, `jsBraiding_comp_op_jsBraiding` the two composition identities
  `c^{φ^op}_{A,B} ≫ c^φ_{B,A} = id` and `c^φ_{B,A} ≫ c^{φ^op}_{A,B} = id` that
  `lem_unit_endomorphism_symmetric_monoidal` (step 4) needs; all three follow from
  `op_jsBraiding` without `sorry`.

Source: the agent's statement (`proof_source.by = "agent"`): neither Joyal–Street, *Braided
monoidal categories* (1986), §3, Proposition 3 and its remarks (PDF pp. 13-15,
`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` lines 879-1010), nor
Cheng–Gurski, *The periodic table of n-categories for low dimensions II*, §2 "Braidings",
Proposition `jsprop` (`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex` lines
742-800), consider the multiplication `φ ∘ swap`; the 1-categorical fact that the reverse of a
braiding is a braiding is Mathlib's `CategoryTheory.reverseBraiding` (whose braiding is
`(β_ Y X).inv`), and (ii) says that `m.op.braidedCategory` is the reverse of `m.braidedCategory`.

## Conventions

As in `Cattrace.Monoidal.MultiplicationBraiding`: maps compose diagrammatically, `f ≫ g` = "`f` then
`g`"; `λ_A = m.lambda.hom.app A : φ(1, A) ⟶ A`, `ρ_A = m.rho.hom.app A : φ(A, 1) ⟶ A` (Cheng–Gurski's
direction); `φ_2 = μ m.φ`, `φ_2⁻¹ = δ m.φ`; `M × M` carries the componentwise monoidal structure and
its morphisms are written `f ×ₘ g`; `c^φ_{A,B} = m.jsBraiding A B` is the six-factor composite
`(ρ_A⁻¹ ⊗ λ_B⁻¹) ≫ φ_{2,(A,1),(1,B)} ≫ φ(r_A, l_B) ≫ φ(l_A⁻¹, r_B⁻¹) ≫ φ_{2,(1,B),(A,1)}⁻¹ ≫
(λ_B ⊗ ρ_A)`, and `m.jsBraidingIso A B` the same composite of isomorphisms, with
`(m.jsBraidingIso A B).hom = m.jsBraiding A B` by definition. The data of `m.op` in terms of `m`:
`op_μ`, `op_δ`, `op_φ_map`, `op_lambda_hom_app`, `op_lambda_inv_app`, `op_rho_hom_app`,
`op_rho_inv_app` of `Cattrace.Monoidal.MultiplicationOp`.

## Main declarations

* `Cattrace.Multiplication.op_jsBraiding m A B : m.op.jsBraiding A B = (m.jsBraidingIso B A).inv`,
  the node's (ii) (proof in the docstring).
* `Cattrace.Multiplication.op_jsBraidingIso m A B : m.op.jsBraidingIso A B = (m.jsBraidingIso B A).symm`.
* `Cattrace.Multiplication.op_jsBraiding_comp_jsBraiding m A B : m.op.jsBraiding A B ≫ m.jsBraiding B A = 𝟙 (A ⊗ B)`
  and `Cattrace.Multiplication.jsBraiding_comp_op_jsBraiding m A B : m.jsBraiding B A ≫ m.op.jsBraiding A B = 𝟙 (B ⊗ A)`.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace

namespace Multiplication

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (m : Multiplication M)

/-- (ii) of DAG node `lem_opposite_multiplication_braiding`: the Joyal–Street braiding of the
opposite multiplication `φ^op = m.op` is the reverse of that of `φ = m`,
`c^{φ^op}_{A,B} = (c^φ_{B,A})⁻¹ : A ⊗ B ⟶ B ⊗ A`, where `(c^φ_{B,A})⁻¹ = (m.jsBraidingIso B A).inv`
is the inverse of the isomorphism `c^φ_{B,A} : B ⊗ A ⟶ A ⊗ B`. Explicitly, both sides are the
composite `(λ_A⁻¹ ⊗ ρ_B⁻¹) ≫ φ_{2,(1,A),(B,1)} ≫ φ(l_B, r_A) ≫ φ(r_B⁻¹, l_A⁻¹) ≫ φ_{2,(B,1),(1,A)}⁻¹ ≫
(ρ_B ⊗ λ_A) : A ⊗ B ⟶ φ(1, A) ⊗ φ(B, 1) ⟶ φ(1 ⊗ B, A ⊗ 1) ⟶ φ(B, A) ⟶ φ(B ⊗ 1, 1 ⊗ A) ⟶
φ(B, 1) ⊗ φ(1, A) ⟶ B ⊗ A`. In particular `c^{φ^op}` is Mathlib's `reverseBraiding` of `c^φ`.

**Proof** (steps 6-8 of the node; the agent's, no document states it).

* Step 6, the left side. By definition (`jsBraiding` for the multiplication `m.op`),
  `m.op.jsBraiding A B = (ρ^op_A⁻¹ ⊗ λ^op_B⁻¹) ≫ φ^op_{2,(A,1),(1,B)} ≫ φ^op(r_A, l_B) ≫
  φ^op(l_A⁻¹, r_B⁻¹) ≫ (φ^op_{2,(1,B),(A,1)})⁻¹ ≫ (λ^op_B ⊗ ρ^op_A)`. Substituting the data of the
  opposite multiplication (`op_rho_inv_app`, `op_lambda_inv_app`: `ρ^op_A⁻¹ = λ_A⁻¹`,
  `λ^op_B⁻¹ = ρ_B⁻¹`; `op_μ`: `φ^op_{2,(A,1),(1,B)} = μ m.φ (1, A) (B, 1) = φ_{2,(1,A),(B,1)}`;
  `op_φ_map`: `φ^op(r_A, l_B) = φ(l_B, r_A)` and `φ^op(l_A⁻¹, r_B⁻¹) = φ(r_B⁻¹, l_A⁻¹)`; `op_δ`:
  `(φ^op_{2,(1,B),(A,1)})⁻¹ = δ m.φ (B, 1) (1, A) = φ_{2,(B,1),(1,A)}⁻¹`; `op_lambda_hom_app`,
  `op_rho_hom_app`: `λ^op_B = ρ_B`, `ρ^op_A = λ_A`) gives the composite displayed above.
* Step 7, the right side before inversion. `m.jsBraiding B A = (ρ_B⁻¹ ⊗ λ_A⁻¹) ≫ φ_{2,(B,1),(1,A)} ≫
  φ(r_B, l_A) ≫ φ(l_B⁻¹, r_A⁻¹) ≫ φ_{2,(1,A),(B,1)}⁻¹ ≫ (λ_A ⊗ ρ_B) : B ⊗ A ⟶ A ⊗ B`, and
  `m.jsBraidingIso B A` is this composite as a composite of isomorphisms (`(ρ⁻¹ ⊗ λ⁻¹)` as
  `m.rho.symm.app B ⊗ᵢ m.lambda.symm.app A`, the tensor constraint `μIso m.φ (B, 1) (1, A)`,
  `m.φ.mapIso` of the unitor isomorphisms, `(μIso m.φ (1, A) (B, 1)).symm`,
  `m.lambda.app A ⊗ᵢ m.rho.app B`).
* Step 8, the comparison. The inverse of a composite of isomorphisms is the composite of the
  inverses in the opposite order (`Iso.trans_inv`), so `(m.jsBraidingIso B A).inv =
  (λ_A ⊗ ρ_B)⁻¹ ≫ (φ_{2,(1,A),(B,1)}⁻¹)⁻¹ ≫ φ(l_B⁻¹, r_A⁻¹)⁻¹ ≫ φ(r_B, l_A)⁻¹ ≫ φ_{2,(B,1),(1,A)}⁻¹ ≫
  (ρ_B⁻¹ ⊗ λ_A⁻¹)⁻¹`, and the six inverses are `λ_A⁻¹ ⊗ ρ_B⁻¹` (`⊗` is a functor, `tensorIso_inv`),
  `φ_{2,(1,A),(B,1)}` (`Iso.symm_inv`), `φ(l_B, r_A)` and `φ(r_B⁻¹, l_A⁻¹)` (`φ` is a functor on
  `M × M`, whose inverses are componentwise, `Functor.mapIso_inv`, `Iso.prod_inv`),
  `φ_{2,(B,1),(1,A)}⁻¹` (`μIso_inv = δ`) and `ρ_B ⊗ λ_A`: the composite of step 6, factor by factor.
  Hence `m.op.jsBraiding A B = (m.jsBraidingIso B A).inv`. ∎

In Lean the two sides unfold (`jsBraiding`, `jsBraidingIso`, `Iso.trans_inv`, `tensorIso_inv`,
`Category.assoc`, then `Iso.app_inv`, `Iso.symm_inv`, `Functor.mapIso_inv`, `Iso.prod`,
`Functor.Monoidal.μIso_inv`, `Functor.Monoidal.μIso_hom`) to six-fold composites that agree after
rewriting with `op_μ`, `op_δ`, `op_φ_map`, `op_lambda_inv_app`, `op_rho_inv_app`,
`op_lambda_hom_app`, `op_rho_hom_app`. The unfolding of `jsBraidingIso` and the reassociation are
by `erw`: the composite of isomorphisms is type-correct only up to unfolding the product monoidal
structure (`(B, 1) ⊗ (1, A)` against `(B ⊗ 1, 1 ⊗ A)`), so `rw`/`simp` do not match
`(α ≪≫ β).inv` and `(f ≫ g) ≫ h` inside it. -/
theorem op_jsBraiding (A B : M) :
    m.op.jsBraiding A B = (m.jsBraidingIso B A).inv := by
  erw [jsBraidingIso, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv,
    tensorIso_inv, tensorIso_inv]
  repeat erw [Category.assoc]
  simp only [jsBraiding, Iso.app_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, op_rho_inv_app, op_lambda_inv_app,
    op_lambda_hom_app, op_rho_hom_app, op_μ, op_δ, op_φ_map]
  rfl

/-- (ii) as an equation between isomorphisms: `c^{φ^op}_{A,B}`, as the isomorphism
`m.op.jsBraidingIso A B : A ⊗ B ≅ B ⊗ A`, is the inverse isomorphism of `c^φ_{B,A}`; by
`Iso.ext` from `op_jsBraiding`. -/
theorem op_jsBraidingIso (A B : M) :
    m.op.jsBraidingIso A B = (m.jsBraidingIso B A).symm :=
  Iso.ext (by rw [jsBraidingIso_hom, op_jsBraiding, Iso.symm_hom])

/-- `c^{φ^op}_{A,B} ≫ c^φ_{B,A} = id_{A ⊗ B}`: the form of (ii) that
`lem_unit_endomorphism_symmetric_monoidal` uses (its step 4, with `c^φ = γ`), from `op_jsBraiding`
and `Iso.inv_hom_id`. -/
@[reassoc]
theorem op_jsBraiding_comp_jsBraiding (A B : M) :
    m.op.jsBraiding A B ≫ m.jsBraiding B A = 𝟙 (A ⊗ B) := by
  rw [op_jsBraiding, ← jsBraidingIso_hom, Iso.inv_hom_id]

/-- `c^φ_{B,A} ≫ c^{φ^op}_{A,B} = id_{B ⊗ A}`, from `op_jsBraiding` and `Iso.hom_inv_id`. -/
@[reassoc]
theorem jsBraiding_comp_op_jsBraiding (A B : M) :
    m.jsBraiding B A ≫ m.op.jsBraiding A B = 𝟙 (B ⊗ A) := by
  rw [op_jsBraiding, ← jsBraidingIso_hom, Iso.hom_inv_id]

end Multiplication

end Cattrace
