import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Multiplications on a monoidal category

A *multiplication* on a monoidal category `M` (Joyal–Street, *Braided monoidal categories*,
Macquarie Math. Reports 860081 (1986), §3 "Multiplications on monoidal categories", PDF pp. 12-13,
`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` lines 879-949; Cheng–Gurski,
*The periodic table of n-categories for low dimensions II*, Definition labeled `defmult`,
`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex` line 745, printed as Definition 2
on p. 22 of 0706.2307.pdf). DAG node `cheng_gurski_defn_2`.

With `M × M` carrying the componentwise monoidal structure
(`CategoryTheory.MonoidalCategory.prodMonoidal`), a multiplication consists of

* a strong monoidal functor `φ : M × M ⥤ M` (`CategoryTheory.Functor.Monoidal`): the functor with
  its tensor constraint `φ_2 = μ φ (A, B) (A', B') : φ(A, B) ⊗ φ(A', B') ≅ φ(A ⊗ A', B ⊗ B')` and
  unit constraint `φ_0 = ε φ : 1 ≅ φ(1, 1)`, satisfying the axioms MF1-MF3 of a monoidal functor;
* invertible monoidal natural transformations `λ : φ ∘ (1, id) ⇒ id_M` and `ρ : φ ∘ (id, 1) ⇒ id_M`
  (`CategoryTheory.NatTrans.IsMonoidal`), where `(1, id) : M ⥤ M × M`, `A ↦ (1, A)`, and
  `(id, 1) : A ↦ (A, 1)` are the strong monoidal functors whose unit constraints are identities and
  whose tensor constraints are `(l_1, id)` and `(id, l_1)`, with `l_1 = r_1 : 1 ⊗ 1 ≅ 1` the unitor.

Unwinding the monoidality of `λ` and `ρ` (DAG node, (P1) and (P2)), with maps composed in
diagrammatic order `f ≫ g` = "`f` then `g`":

* (P1) `φ_{2,(1,A),(1,B)} ≫ φ(l_1, id_{A ⊗ B}) ≫ λ_{A ⊗ B} = λ_A ⊗ λ_B` as maps
  `φ(1, A) ⊗ φ(1, B) ⟶ A ⊗ B`, and `φ_0 ≫ λ_1 = id_1`;
* (P2) `φ_{2,(A,1),(B,1)} ≫ φ(id_{A ⊗ B}, l_1) ≫ ρ_{A ⊗ B} = ρ_A ⊗ ρ_B` as maps
  `φ(A, 1) ⊗ φ(B, 1) ⟶ A ⊗ B`, and `φ_0 ≫ ρ_1 = id_1`.

These are the theorems `Multiplication.lambda_tensor`, `lambda_unit`, `rho_tensor`, `rho_unit`
below, proved by unfolding Mathlib's `IsMonoidal` for the composite functors; they certify that the
encoding says exactly what the node says.

## Direction of the unit constraints

Joyal–Street write the unit constraints towards the functor, `λ_A : A ≅ φ(I, A)`,
`ρ_A : A ≅ φ(A, I)`, with `λ_I = φ_0 = ρ_I` and the diagrams P1 (PDF p. 13); Cheng–Gurski's
Definition 2 writes them towards the identity, `λ : φ ∘ (I × id) ⇒ id`, `ρ : φ ∘ (id × I) ⇒ id`.
This module takes Cheng–Gurski's direction, as the DAG node does; the two are related by inverting
`λ` and `ρ`.

## Main definitions

* `Cattrace.Multiplication M`: the structure.
* `Cattrace.sectRUnitMonoidal`, `Cattrace.sectLUnitMonoidal`: the strong monoidal structures on the
  unit functors `(1, id) = Prod.sectR (𝟙_ M) M` and `(id, 1) = Prod.sectL M (𝟙_ M)`, which Mathlib
  lacks; their constraints are given by the `simp` lemmas `sectRUnit_ε`, `sectRUnit_μ`, ... .

## Design

* Mathlib's classes are reused rather than re-stated: `φ.Monoidal` carries `φ_2`, `φ_0` and MF1-MF3
  (with the API `μ_natural_left/right`, `associativity`, `left_unitality`, `right_unitality`, `μ_δ`,
  ...), and `NatTrans.IsMonoidal` carries the monoidality of `λ` and `ρ`. A multiplication is built
  from explicit data through `Functor.CoreMonoidal.toMonoidal` (isomorphisms `εIso`, `μIso` and the
  five axioms, which are exactly the node's (i)) and two `IsMonoidal` instances whose two equations
  each are, after `simp`, exactly (P1) and (P2). The instances are fields of the structure, made
  instances by `attribute [instance]`, so that for `m : Multiplication M` the whole Mathlib API of
  monoidal functors and transformations applies to `m.φ`, `m.lambda.hom`, `m.rho.hom`.
* The examples of the node are not in this module: Joyal–Street Proposition 2 (a braided category's
  `⊗` with the middle-four interchange, Mathlib's `BraidedCategory.tensorMonoidal`, and `λ := l`,
  `ρ := r`) is checked in the sandbox; the multiplication on `B(I, I)` of a monoidal bicategory is
  `lem_unit_endomorphism_multiplication`.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

section UnitFunctors

/-- The functor `(1, id) : M ⥤ M × M`, `A ↦ (1, A)`, `f ↦ (id_1, f)` (Mathlib's
`Prod.sectR (𝟙_ M) M`), as a strong monoidal functor (Cheng–Gurski Definition 2, degen2.tex line
745: "the canonical monoidal functor whose value on the single object is the unit of `M` and whose
structure constraints are given by unique coherence isomorphisms"; Joyal–Street §3, p. 13, the
pseudo-identity): its unit constraint `(1, 1) ⟶ (1, 1)` is the identity and its tensor constraint
at `(A, B)` is `(l_1, id_{A ⊗ B}) : (1 ⊗ 1, A ⊗ B) ⟶ (1, A ⊗ B)`, with `l_1 : 1 ⊗ 1 ≅ 1` the unitor
(`l_1 = r_1`, `MonoidalCategory.unitors_equal`). -/
instance sectRUnitMonoidal : (Prod.sectR (𝟙_ M) M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun A B => (λ_ (𝟙_ M)).prod (Iso.refl (A ⊗ B))
      μIso_hom_natural_left := fun _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectR, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      μIso_hom_natural_right := fun _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectR, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      associativity := fun _ _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectR, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      left_unitality := fun _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectR, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      right_unitality := fun _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectR, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal] }

/-- The functor `(id, 1) : M ⥤ M × M`, `A ↦ (A, 1)`, `f ↦ (f, id_1)` (Mathlib's
`Prod.sectL M (𝟙_ M)`), as a strong monoidal functor (Cheng–Gurski Definition 2, degen2.tex line
745; Joyal–Street §3, p. 13): its unit constraint `(1, 1) ⟶ (1, 1)` is the identity and its tensor
constraint at `(A, B)` is `(id_{A ⊗ B}, l_1) : (A ⊗ B, 1 ⊗ 1) ⟶ (A ⊗ B, 1)`, with `l_1 : 1 ⊗ 1 ≅ 1`
the unitor (`l_1 = r_1`, `MonoidalCategory.unitors_equal`). -/
instance sectLUnitMonoidal : (Prod.sectL M (𝟙_ M)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun A B => (Iso.refl (A ⊗ B)).prod (λ_ (𝟙_ M))
      μIso_hom_natural_left := fun _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectL, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      μIso_hom_natural_right := fun _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectL, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      associativity := fun _ _ _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectL, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      left_unitality := fun _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectL, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal]
      right_unitality := fun _ => by
        ext <;> dsimp only [Iso.prod, Prod.sectL, Prod.mkHom, Iso.refl, prodMonoidal] <;>
          simp [unitors_equal] }

/-- The unit constraint of `(1, id)` is the identity. -/
@[simp] theorem sectRUnit_ε : ε (Prod.sectR (𝟙_ M) M) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The tensor constraint of `(1, id)` at `(A, B)` is `(l_1, id_{A ⊗ B})`. -/
@[simp] theorem sectRUnit_μ (A B : M) :
    μ (Prod.sectR (𝟙_ M) M) A B = (λ_ (𝟙_ M)).hom ×ₘ 𝟙 (A ⊗ B) := rfl

/-- The inverse unit constraint of `(1, id)` is the identity. -/
@[simp] theorem sectRUnit_η : η (Prod.sectR (𝟙_ M) M) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The inverse tensor constraint of `(1, id)` at `(A, B)` is `(l_1⁻¹, id_{A ⊗ B})`. -/
@[simp] theorem sectRUnit_δ (A B : M) :
    δ (Prod.sectR (𝟙_ M) M) A B = (λ_ (𝟙_ M)).inv ×ₘ 𝟙 (A ⊗ B) := rfl

/-- The unit constraint of `(id, 1)` is the identity. -/
@[simp] theorem sectLUnit_ε : ε (Prod.sectL M (𝟙_ M)) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The tensor constraint of `(id, 1)` at `(A, B)` is `(id_{A ⊗ B}, l_1)`. -/
@[simp] theorem sectLUnit_μ (A B : M) :
    μ (Prod.sectL M (𝟙_ M)) A B = 𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom := rfl

/-- The inverse unit constraint of `(id, 1)` is the identity. -/
@[simp] theorem sectLUnit_η : η (Prod.sectL M (𝟙_ M)) = 𝟙 (𝟙_ M, 𝟙_ M) := rfl

/-- The inverse tensor constraint of `(id, 1)` at `(A, B)` is `(id_{A ⊗ B}, l_1⁻¹)`. -/
@[simp] theorem sectLUnit_δ (A B : M) :
    δ (Prod.sectL M (𝟙_ M)) A B = 𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).inv := rfl

end UnitFunctors

/-- A **multiplication** on a monoidal category `(M, ⊗, 1)` (Joyal–Street 1986, §3, PDF p. 13;
Cheng–Gurski, Definition 2, degen2.tex line 745; DAG node `cheng_gurski_defn_2`): a strong monoidal
functor `φ : M × M ⥤ M`, for `M × M` with the componentwise monoidal structure, together with
invertible monoidal natural transformations `λ : φ ∘ (1, id) ⇒ id_M` and `ρ : φ ∘ (id, 1) ⇒ id_M`,
the unit functors `(1, id)`, `(id, 1)` carrying the monoidal structures `sectRUnitMonoidal`,
`sectLUnitMonoidal`. The monoidality of `λ` and `ρ` unwinds to the equations (P1), (P2) of the node,
`Multiplication.lambda_tensor`, `lambda_unit`, `rho_tensor`, `rho_unit`. -/
structure Multiplication where
  /-- The binary operation `φ : M × M ⥤ M`, `(A, B) ↦ φ(A, B)`, `(f, g) ↦ φ(f, g)` (Joyal–Street
  §3, p. 12, "a binary operation on an object `V` of `MC` is a strong monoidal functor
  `φ : V × V → V`"; Cheng–Gurski, "a monoidal functor `φ : M × M → M`"). -/
  φ : M × M ⥤ M
  /-- The strong monoidal structure of `φ`: the tensor constraint `φ_2 = μ φ (A, B) (A', B') :
  φ(A, B) ⊗ φ(A', B') ⟶ φ(A ⊗ A', B ⊗ B')` and unit constraint `φ_0 = ε φ : 1 ⟶ φ(1, 1)`, both
  invertible, with the axioms MF1-MF3 of a monoidal functor (Joyal–Street §3, p. 12, MF3 written out
  for a binary operation). -/
  [monoidal : φ.Monoidal]
  /-- The left unit constraint `λ : φ ∘ (1, id) ⇒ id_M`, a natural isomorphism with components
  `λ_A : φ(1, A) ⟶ A` (Cheng–Gurski, "`λ : φ ∘ (I × id) ⇒ id`"; Joyal–Street's `λ_A : A ≅ φ(I, A)`
  is its inverse). -/
  lambda : Prod.sectR (𝟙_ M) M ⋙ φ ≅ 𝟭 M
  /-- The right unit constraint `ρ : φ ∘ (id, 1) ⇒ id_M`, a natural isomorphism with components
  `ρ_A : φ(A, 1) ⟶ A` (Cheng–Gurski, "`ρ : φ ∘ (id × I) ⇒ id`"; Joyal–Street's `ρ_A : A ≅ φ(A, I)`
  is its inverse). -/
  rho : Prod.sectL M (𝟙_ M) ⋙ φ ≅ 𝟭 M
  /-- `λ` is a monoidal natural transformation (Cheng–Gurski, "invertible monoidal transformations";
  Joyal–Street's `λ_I = φ_0` and the left diagram P1, p. 13): unwound, this is (P1) of the DAG node,
  `φ_{2,(1,A),(1,B)} ≫ φ(l_1, id) ≫ λ_{A ⊗ B} = λ_A ⊗ λ_B` and `φ_0 ≫ λ_1 = id_1`
  (`Multiplication.lambda_tensor`, `Multiplication.lambda_unit`). -/
  [lambda_monoidal : NatTrans.IsMonoidal lambda.hom]
  /-- `ρ` is a monoidal natural transformation (Cheng–Gurski, "invertible monoidal transformations";
  Joyal–Street's `ρ_I = φ_0` and the right diagram P1, p. 13): unwound, this is (P2) of the DAG
  node, `φ_{2,(A,1),(B,1)} ≫ φ(id, l_1) ≫ ρ_{A ⊗ B} = ρ_A ⊗ ρ_B` and `φ_0 ≫ ρ_1 = id_1`
  (`Multiplication.rho_tensor`, `Multiplication.rho_unit`). -/
  [rho_monoidal : NatTrans.IsMonoidal rho.hom]

namespace Multiplication

attribute [instance] monoidal lambda_monoidal rho_monoidal

variable {M} (m : Multiplication M)

/-- (P1), tensor part (DAG node `cheng_gurski_defn_2`; Joyal–Street's left diagram P1, p. 13, with
`λ` inverted): `φ_{2,(1,A),(1,B)} ≫ φ(l_1, id_{A ⊗ B}) ≫ λ_{A ⊗ B} = λ_A ⊗ λ_B` as maps
`φ(1, A) ⊗ φ(1, B) ⟶ A ⊗ B`. This is the `tensor` equation of `NatTrans.IsMonoidal m.lambda.hom`,
unfolded along `Functor.LaxMonoidal.comp` and `sectRUnit_μ`. -/
@[reassoc]
theorem lambda_tensor (A B : M) :
    μ m.φ (𝟙_ M, A) (𝟙_ M, B) ≫ m.φ.map ((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (A ⊗ B)) ≫
        m.lambda.hom.app (A ⊗ B) =
      m.lambda.hom.app A ⊗ₘ m.lambda.hom.app B := by
  have h := NatTrans.IsMonoidal.tensor (τ := m.lambda.hom) A B
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, sectRUnit_μ, Functor.comp_obj,
    Functor.id_obj, Category.assoc, Category.comp_id] at h
  exact h

/-- (P1), unit part (DAG node `cheng_gurski_defn_2`; Joyal–Street's `λ_I = φ_0`, p. 13, with `λ`
inverted): `φ_0 ≫ λ_1 = id_1`. This is the `unit` equation of `NatTrans.IsMonoidal m.lambda.hom`,
unfolded along `Functor.LaxMonoidal.comp` and `sectRUnit_ε`. -/
@[reassoc]
theorem lambda_unit : ε m.φ ≫ m.lambda.hom.app (𝟙_ M) = 𝟙 (𝟙_ M) := by
  have h := NatTrans.IsMonoidal.unit (τ := m.lambda.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, sectRUnit_ε, Category.assoc] at h
  erw [Functor.map_id, Category.id_comp] at h
  exact h

/-- (P2), tensor part (DAG node `cheng_gurski_defn_2`; Joyal–Street's right diagram P1, p. 13, with
`ρ` inverted): `φ_{2,(A,1),(B,1)} ≫ φ(id_{A ⊗ B}, l_1) ≫ ρ_{A ⊗ B} = ρ_A ⊗ ρ_B` as maps
`φ(A, 1) ⊗ φ(B, 1) ⟶ A ⊗ B`. This is the `tensor` equation of `NatTrans.IsMonoidal m.rho.hom`,
unfolded along `Functor.LaxMonoidal.comp` and `sectLUnit_μ`. -/
@[reassoc]
theorem rho_tensor (A B : M) :
    μ m.φ (A, 𝟙_ M) (B, 𝟙_ M) ≫ m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom) ≫
        m.rho.hom.app (A ⊗ B) =
      m.rho.hom.app A ⊗ₘ m.rho.hom.app B := by
  have h := NatTrans.IsMonoidal.tensor (τ := m.rho.hom) A B
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, sectLUnit_μ, Functor.comp_obj,
    Functor.id_obj, Category.assoc, Category.comp_id] at h
  exact h

/-- (P2), unit part (DAG node `cheng_gurski_defn_2`; Joyal–Street's `ρ_I = φ_0`, p. 13, with `ρ`
inverted): `φ_0 ≫ ρ_1 = id_1`. This is the `unit` equation of `NatTrans.IsMonoidal m.rho.hom`,
unfolded along `Functor.LaxMonoidal.comp` and `sectLUnit_ε`. -/
@[reassoc]
theorem rho_unit : ε m.φ ≫ m.rho.hom.app (𝟙_ M) = 𝟙 (𝟙_ M) := by
  have h := NatTrans.IsMonoidal.unit (τ := m.rho.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, sectLUnit_ε, Category.assoc] at h
  erw [Functor.map_id, Category.id_comp] at h
  exact h

end Multiplication

end Cattrace
