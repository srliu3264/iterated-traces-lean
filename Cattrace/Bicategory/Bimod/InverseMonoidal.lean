import Mathlib.Algebra.Category.AlgCat.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# `AlgCat k → Mon (ModuleCat k)` is a strong symmetric monoidal functor

DAG node `lem_mon_module_equivalence_algebra_monoidal`. Let `k` be a commutative ring and let
`G = ModuleCat.MonModuleEquivalenceAlgebra.inverse : AlgCat k ⥤ Mon (ModuleCat k)` be the inverse of
Mathlib's equivalence `ModuleCat.monModuleEquivalenceAlgebra : Mon (ModuleCat k) ≌ AlgCat k`
(`Mathlib/CategoryTheory/Monoidal/Internal/Module.lean`): `G A` is the `k`-module `A` with
multiplication `LinearMap.mul' k A` and unit `Algebra.linearMap k A`, and `G f` is `f` as a linear
map. This module shows that `G` is a strong symmetric monoidal functor
(`CategoryTheory.Functor.Monoidal`, `CategoryTheory.Functor.Braided`) from `AlgCat k` with Mathlib's
tensor product of `k`-algebras (`A ⊗ B = AlgCat.of k (A ⊗[k] B)`, unit `k`;
`AlgCat.instMonoidalCategory`, `AlgCat.instSymmetricCategory`,
`Mathlib/Algebra/Category/AlgCat/{Monoidal,Symmetric}.lean`) to `Mon (ModuleCat k)` with Mathlib's
tensor product of monoid objects (`Mon.monMonoidal`, `Mathlib/CategoryTheory/Monoidal/Mon.lean`:
`M ⊗ N` is the module `M.X ⊗ N.X` with multiplication `tensorμ ≫ (μ ⊗ₘ μ)` and unit
`(λ_ _).inv ≫ (η ⊗ₘ η)`; the unit is the trivial monoid on `𝟙_ = k`).

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
`literature/iterated_traces-src/iterated_traces.tex` line 983 (the Morita bicategory "is monoidal
under the tensor product over `Z`"; rings are the case `k = ℤ`, and the algebra tensor product is
the one the target `thm_morita_symmetric_monoidal` names). The statement itself is Mathlib
bookkeeping and is in no document: the two tensor products of `k`-algebras, as algebras and as
monoid objects in `k`-modules, have the same underlying module on the nose and the same
multiplication and unit propositionally.

## The constraints have identity underlying maps

The underlying modules coincide on the nose:
`(G A ⊗ G B).X = ModuleCat.of k A ⊗ ModuleCat.of k B = ModuleCat.of k (A ⊗[k] B) = (G (A ⊗ B)).X`
(the tensor product of `ModuleCat k` is `of k (TensorProduct k _ _)`, and the module structure of
the algebra `A ⊗[k] B` is that of the tensor product of modules), and likewise
`(𝟙_ (Mon (ModuleCat k))).X = of k k = (G (𝟙_ (AlgCat k))).X`. Mathlib relies on the same
definitional equalities when it induces the monoidal structure of `AlgCat k` from that of
`ModuleCat k` along the forgetful functor with `Iso.refl` constraints. So the constraints
`μ_{A,B} : G A ⊗ G B ≅ G (A ⊗ B)` (`inverseμIso`) and `ε : 𝟙_ ≅ G k` (`inverseεIso`) are the monoid
isomorphisms whose underlying linear maps are the identities; what has to be proved is that the
identity is a homomorphism of monoid objects:

* multiplication: `tensorμ ≫ (mul' ⊗ₘ mul')` sends `(a ⊗ b) ⊗ (a' ⊗ b')` to `(a ⊗ a') ⊗ (b ⊗ b')`
  and then to `a a' ⊗ b b'`, which is `(a ⊗ b)(a' ⊗ b')` in the algebra `A ⊗[k] B`
  (`Algebra.TensorProduct.tmul_mul_tmul`), i.e. `mul'` of `A ⊗[k] B`; both are linear maps out of
  `(A ⊗ B) ⊗ (A ⊗ B)`, determined by their values on pure tensors (`TensorProduct.ext_fourfold'`),
  where they agree by `tmul_mul_tmul` (the multiplication of the algebra `A ⊗[k] B` is a sealed
  definition in Mathlib, so this one step is not definitional): `inverse_tensorObj_mul_apply`,
  `inverse_tensorObj_mul`;
* unit: `(λ_ k).inv ≫ (η ⊗ₘ η)` sends `1` to `1 ⊗ 1 = algebraMap k A 1 ⊗ algebraMap k B 1`, and
  `Algebra.linearMap k (A ⊗[k] B)` sends `1` to `1 = 1 ⊗ 1` (`Algebra.TensorProduct.one_def`); a
  linear map out of `k` is determined by its value at `1` (`inverse_tensorObj_one_apply`,
  `inverse_tensorObj_one`);
* for `ε`: the trivial monoid on `k` has multiplication `(λ_ k).hom`, `r ⊗ s ↦ r • s = r s`, i.e.
  `mul' k k`, and unit `𝟙 k = Algebra.linearMap k k` (`inverse_tensorUnit_mul`,
  `inverse_tensorUnit_one`).

## `G` of the constraints of `AlgCat k`

The monoidal and symmetric structure of `AlgCat k` is induced from `ModuleCat k` along the
forgetful functor with identity constraints, so the underlying maps of its associator, unitors
and braiding (`Algebra.TensorProduct.assoc`, `lid`, `rid`, `comm`) are the associator, unitors and
braiding of `ModuleCat k` (`TensorProduct.assoc`, `lid`, `rid`, `comm`) on the underlying modules:
`inverse_map_associator_hom_hom`, `inverse_map_leftUnitor_hom_hom`,
`inverse_map_rightUnitor_hom_hom`, `inverse_map_braiding_hom_hom` and their `_inv_hom`
counterparts, each by `TensorProduct.ext` and `rfl` on pure tensors; `G` of a whiskering or a tensor
of algebra maps is the whiskering or tensor of the linear maps (`inverse_map_whiskerLeft_hom`,
`inverse_map_whiskerRight_hom`, `inverse_map_tensorHom_hom`, all `rfl`).

## The axioms

The axioms of a strong symmetric monoidal functor (naturality of `μ` in both variables,
associativity, left and right unitality, compatibility with the braidings) are equations between
homomorphisms of monoid objects, which are determined by their underlying linear maps
(`Mon.Hom.ext'`); those are linear maps out of tensor products, determined by their values on pure
tensors (`ModuleCat.hom_ext`, `TensorProduct.ext'`, `ext_threefold`); and on a pure tensor both
sides of each equation are built in the same way from identities and the constraints of
`ModuleCat k`, so they are definitionally equal (`rfl`). The `Monoidal` instance is
`Functor.CoreMonoidal.toMonoidal` of `inverseCoreMonoidal`; the `Braided` instance adds the
braiding equation `inverse_braided`.

## For the users

`def_mod_alg_double_category` and `lem_mod_alg_double_category_symmetric_monoidal` read `G A` as
`Cattrace.Morita.toMon A` and use: the monoid isomorphisms `Functor.Monoidal.μIso inverse A B`
(= `inverseμIso A B`) and `Functor.Monoidal.εIso inverse` (= `inverseεIso`), whose `.hom.hom` and
`.inv.hom` are `𝟙 _` by `rfl` (`inverse_μ_hom`, `inverse_δ_hom`, `inverse_ε_hom`, `inverse_η_hom`);
the coherences `Functor.LaxMonoidal.associativity`, `left_unitality`, `right_unitality`,
`μ_natural_left`, `μ_natural_right` and `Functor.LaxBraided.braided` (Mathlib's API for the
instances); and the eight `inverse_map_*_hom` lemmas on the constraints. A Lean caution: the
two sides of `inverse_μ_hom` have types `(G A ⊗ G B).X ⟶ (G (A ⊗ B)).X` and
`(G A ⊗ G B).X ⟶ (G A ⊗ G B).X`, equal only after unfolding `inverse` (default transparency), so
`simp` lemmas such as `Category.comp_id` do not fire on `f ≫ 𝟙 _` across that equality; equations
between such composites are proved pointwise (`ModuleCat.hom_ext`, `TensorProduct.ext'`, `rfl`), as
here, or after `erw`/`change`. The consequence for restricted external tensor products of bimodules
(step 5 of the node) is stated with `def_bimod_restrict` in the user node, not here.

## Conventions

Composition is diagrammatic (`f ≫ g` is `f` then `g`) as in Mathlib. `η[M]`, `μ[M]` are the unit and
multiplication of the monoid object `M` (`MonObj`); `Functor.LaxMonoidal.ε`, `μ` and
`Functor.OplaxMonoidal.η`, `δ` are the constraints of a monoidal functor and their inverses, written
with their namespaces to keep them apart from the monoid notation.
-/

universe u

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)

namespace Cattrace.Bimod

noncomputable section

variable {k : Type u} [CommRing k]

section UnderlyingMaps

/-- The unit of the monoid object `G A` is `Algebra.linearMap k A`, `r ↦ r • 1`
(`ModuleCat.MonModuleEquivalenceAlgebra.inverseObj_one`, stated for `inverse.obj A`). -/
@[simp]
theorem inverse_obj_one (A : AlgCat.{u} k) :
    η[(inverse.obj A).X] = ModuleCat.ofHom (Algebra.linearMap k A) := rfl

/-- The multiplication of the monoid object `G A` is `LinearMap.mul' k A`, `a ⊗ b ↦ a b`
(`ModuleCat.MonModuleEquivalenceAlgebra.inverseObj_mul`, stated for `inverse.obj A`). -/
@[simp]
theorem inverse_obj_mul (A : AlgCat.{u} k) :
    μ[(inverse.obj A).X] = ModuleCat.ofHom (LinearMap.mul' k A) := rfl

/-- `G (f ▷ C)` is `G f ▷ G C` on the underlying modules: `Algebra.TensorProduct.map f (AlgHom.id)`
as a linear map is `TensorProduct.map f.toLinearMap LinearMap.id`. -/
@[simp]
theorem inverse_map_whiskerRight_hom {A B : AlgCat.{u} k} (f : A ⟶ B) (C : AlgCat.{u} k) :
    (inverse.map (f ▷ C)).hom = (inverse.map f).hom ▷ (inverse.obj C).X := rfl

/-- `G (A ◁ f)` is `G A ◁ G f` on the underlying modules. -/
@[simp]
theorem inverse_map_whiskerLeft_hom (A : AlgCat.{u} k) {B C : AlgCat.{u} k} (f : B ⟶ C) :
    (inverse.map (A ◁ f)).hom = (inverse.obj A).X ◁ (inverse.map f).hom := rfl

/-- `G (f ⊗ₘ g)` is `G f ⊗ₘ G g` on the underlying modules. -/
@[simp]
theorem inverse_map_tensorHom_hom {A B C D : AlgCat.{u} k} (f : A ⟶ B) (g : C ⟶ D) :
    (inverse.map (f ⊗ₘ g)).hom = (inverse.map f).hom ⊗ₘ (inverse.map g).hom := rfl

/-- `G` of the associator of `AlgCat k` (`Algebra.TensorProduct.assoc`) has underlying map the
associator of `ModuleCat k` (`TensorProduct.assoc`): both send `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
theorem inverse_map_associator_hom_hom (A B C : AlgCat.{u} k) :
    (inverse.map (α_ A B C).hom).hom =
      (α_ (inverse.obj A).X (inverse.obj B).X (inverse.obj C).X).hom :=
  ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- `G` of the inverse associator of `AlgCat k` has underlying linear map the inverse associator of
`ModuleCat k`: both send `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
theorem inverse_map_associator_inv_hom (A B C : AlgCat.{u} k) :
    (inverse.map (α_ A B C).inv).hom =
      (α_ (inverse.obj A).X (inverse.obj B).X (inverse.obj C).X).inv :=
  ModuleCat.hom_ext (TensorProduct.ext_threefold' fun _ _ _ => rfl)

/-- `G` of the left unitor of `AlgCat k` (`Algebra.TensorProduct.lid`) has underlying linear map the
left unitor of `ModuleCat k` (`TensorProduct.lid`): both send `r ⊗ a` to `r • a`. -/
theorem inverse_map_leftUnitor_hom_hom (A : AlgCat.{u} k) :
    (inverse.map (λ_ A).hom).hom = (λ_ (inverse.obj A).X).hom :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- `G` of the inverse left unitor of `AlgCat k` has underlying linear map the inverse left unitor
of `ModuleCat k`: both send `a` to `1 ⊗ a`. -/
theorem inverse_map_leftUnitor_inv_hom (A : AlgCat.{u} k) :
    (inverse.map (λ_ A).inv).hom = (λ_ (inverse.obj A).X).inv :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `G` of the right unitor of `AlgCat k` (`Algebra.TensorProduct.rid`) has underlying linear map
the right unitor of `ModuleCat k` (`TensorProduct.rid`): both send `a ⊗ r` to `r • a`. -/
theorem inverse_map_rightUnitor_hom_hom (A : AlgCat.{u} k) :
    (inverse.map (ρ_ A).hom).hom = (ρ_ (inverse.obj A).X).hom :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- `G` of the inverse right unitor of `AlgCat k` has underlying linear map the inverse right
unitor of `ModuleCat k`: both send `a` to `a ⊗ 1`. -/
theorem inverse_map_rightUnitor_inv_hom (A : AlgCat.{u} k) :
    (inverse.map (ρ_ A).inv).hom = (ρ_ (inverse.obj A).X).inv :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `G` of the braiding of `AlgCat k` (`Algebra.TensorProduct.comm`) has underlying linear map the
braiding of `ModuleCat k` (`TensorProduct.comm`): both send `a ⊗ b` to `b ⊗ a`. -/
theorem inverse_map_braiding_hom_hom (A B : AlgCat.{u} k) :
    (inverse.map (β_ A B).hom).hom = (β_ (inverse.obj A).X (inverse.obj B).X).hom :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- `G` of the inverse braiding of `AlgCat k` has underlying linear map the inverse braiding of
`ModuleCat k`: both send `b ⊗ a` to `a ⊗ b`. -/
theorem inverse_map_braiding_inv_hom (A B : AlgCat.{u} k) :
    (inverse.map (β_ A B).inv).hom = (β_ (inverse.obj A).X (inverse.obj B).X).inv :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end UnderlyingMaps

section Constraints

/-- On a pure tensor `(a ⊗ b) ⊗ (a' ⊗ b')` the multiplication of `G A ⊗ G B`
(`tensorμ ≫ (mul' ⊗ₘ mul')`: `tensorμ` sends it to `(a ⊗ a') ⊗ (b ⊗ b')`, then `mul' ⊗ₘ mul'` to
`a a' ⊗ b b'`, both definitionally) and the multiplication of `G (A ⊗ B)` (`mul'` of the algebra
`A ⊗[k] B`, which gives `(a ⊗ b)(a' ⊗ b') = a a' ⊗ b b'`, `Algebra.TensorProduct.tmul_mul_tmul`)
agree. -/
theorem inverse_tensorObj_mul_apply (A B : AlgCat.{u} k) (a : A) (b : B) (a' : A) (b' : B) :
    (μ[(inverse.obj A ⊗ inverse.obj B).X]).hom ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b')) =
      (μ[(inverse.obj (A ⊗ B)).X]).hom ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b')) := by
  change (a * a') ⊗ₜ[k] (b * b') = (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b')
  exact (Algebra.TensorProduct.tmul_mul_tmul a a' b b').symm

/-- At `1 : k` the unit of `G A ⊗ G B` (`(λ_ k).inv ≫ (η ⊗ₘ η)`, giving
`algebraMap k A 1 ⊗ algebraMap k B 1 = 1 ⊗ 1`) and the unit of `G (A ⊗ B)`
(`Algebra.linearMap k (A ⊗[k] B)`, giving `algebraMap k (A ⊗[k] B) 1 = 1 = 1 ⊗ 1`,
`Algebra.TensorProduct.one_def`) agree. -/
theorem inverse_tensorObj_one_apply (A B : AlgCat.{u} k) :
    (η[(inverse.obj A ⊗ inverse.obj B).X]).hom (1 : k) =
      (η[(inverse.obj (A ⊗ B)).X]).hom (1 : k) := by
  change algebraMap k A 1 ⊗ₜ[k] algebraMap k B 1 = algebraMap k (A ⊗[k] B) 1
  simp only [map_one, Algebra.TensorProduct.one_def]

/-- The multiplications of `G A ⊗ G B` (`tensorμ ≫ (mul' ⊗ₘ mul')`, the tensor product of monoid
objects) and of `G (A ⊗ B)` (`mul'` of the algebra `A ⊗[k] B`) agree, as linear maps on the common
underlying module `(A ⊗[k] B) ⊗[k] (A ⊗[k] B)`: both are determined by their values on pure tensors
(`TensorProduct.ext_fourfold'`), where they agree (`inverse_tensorObj_mul_apply`). -/
theorem inverse_tensorObj_mul (A B : AlgCat.{u} k) :
    μ[(inverse.obj A ⊗ inverse.obj B).X] = μ[(inverse.obj (A ⊗ B)).X] :=
  ModuleCat.hom_ext (TensorProduct.ext_fourfold' (inverse_tensorObj_mul_apply A B))

/-- The units of `G A ⊗ G B` (`(λ_ k).inv ≫ (η ⊗ₘ η)`) and of `G (A ⊗ B)`
(`Algebra.linearMap k (A ⊗[k] B)`) agree: a linear map out of `k` is determined by its value at `1`
(`LinearMap.ext_ring`), where they agree (`inverse_tensorObj_one_apply`). -/
theorem inverse_tensorObj_one (A B : AlgCat.{u} k) :
    η[(inverse.obj A ⊗ inverse.obj B).X] = η[(inverse.obj (A ⊗ B)).X] :=
  ModuleCat.hom_ext (LinearMap.ext_ring (inverse_tensorObj_one_apply A B))

/-- The multiplication of the unit monoid object `𝟙_ (Mon (ModuleCat k))` (`(λ_ k).hom`,
`r ⊗ s ↦ r • s`) is that of `G k` (`mul' k k`, `r ⊗ s ↦ r s`), definitionally on pure tensors. -/
theorem inverse_tensorUnit_mul :
    μ[(𝟙_ (Mon (ModuleCat.{u} k))).X] = μ[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X] :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The unit of the unit monoid object `𝟙_ (Mon (ModuleCat k))` (`𝟙 k`) is that of `G k`
(`Algebra.linearMap k k = algebraMap k k`, the identity), definitionally. -/
theorem inverse_tensorUnit_one :
    η[(𝟙_ (Mon (ModuleCat.{u} k))).X] = η[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X] :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The monoidal constraint `μ_{A,B} : G A ⊗ G B ≅ G (A ⊗ B)` of `G`: the isomorphism of monoid
objects whose underlying linear map is the identity of `A ⊗[k] B` (`inverse_tensorObj_one_apply`,
`inverse_tensorObj_mul_apply` make the identity a homomorphism of monoid objects; the identity
composed with the unit and multiplication is read through definitional unfolding). -/
def inverseμIso (A B : AlgCat.{u} k) : inverse.obj A ⊗ inverse.obj B ≅ inverse.obj (A ⊗ B) :=
  Mon.mkIso (Iso.refl _)
    (ModuleCat.hom_ext (LinearMap.ext_ring (inverse_tensorObj_one_apply A B)))
    (ModuleCat.hom_ext (TensorProduct.ext_fourfold' (inverse_tensorObj_mul_apply A B)))

/-- The unit constraint `ε : 𝟙_ ≅ G k` of `G`: the isomorphism of monoid objects whose underlying
linear map is the identity of `k` (`inverse_tensorUnit_one`, `inverse_tensorUnit_mul`). -/
def inverseεIso : 𝟙_ (Mon (ModuleCat.{u} k)) ≅ (inverse (R := k)).obj (𝟙_ (AlgCat.{u} k)) :=
  Mon.mkIso (Iso.refl _) (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The underlying linear map of `μ_{A,B}` is the identity. -/
@[simp]
theorem inverseμIso_hom_hom (A B : AlgCat.{u} k) :
    (inverseμIso A B).hom.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- The underlying linear map of `μ_{A,B}⁻¹` is the identity. -/
@[simp]
theorem inverseμIso_inv_hom (A B : AlgCat.{u} k) :
    (inverseμIso A B).inv.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- The underlying linear map of `ε` is the identity. -/
@[simp]
theorem inverseεIso_hom_hom : (inverseεIso (k := k)).hom.hom = 𝟙 (𝟙_ (ModuleCat.{u} k)) := rfl

/-- The underlying linear map of `ε⁻¹` is the identity. -/
@[simp]
theorem inverseεIso_inv_hom : (inverseεIso (k := k)).inv.hom = 𝟙 (𝟙_ (ModuleCat.{u} k)) := rfl

end Constraints

section MonoidalFunctor

/-- `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)` is a strong monoidal functor, with the constraints
`inverseεIso` and `inverseμIso` of identity underlying maps. Each axiom (naturality of `μ` in both
variables, associativity, left and right unitality) is an equation of homomorphisms of monoid
objects, so of their underlying maps (`Mon.Hom.ext'`, `ModuleCat.hom_ext`), which are maps out
of tensor products, so determined on pure tensors (`TensorProduct.ext'`, `ext_threefold`); on a pure
tensor both sides are built from identities and the constraints of `ModuleCat k` in the same way and
are definitionally equal. -/
def inverseCoreMonoidal : (inverse (R := k)).CoreMonoidal where
  εIso := inverseεIso
  μIso := inverseμIso
  μIso_hom_natural_left _ _ :=
    Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  μIso_hom_natural_right _ _ :=
    Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  associativity _ _ _ :=
    Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
  left_unitality _ := Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  right_unitality _ := Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)` is a strong monoidal functor
(`inverseCoreMonoidal`): `Functor.LaxMonoidal.μ inverse A B = (inverseμIso A B).hom` and
`Functor.LaxMonoidal.ε inverse = inverseεIso.hom`, with inverses `δ` and `η`. -/
instance inverseMonoidal : (inverse (R := k)).Monoidal := inverseCoreMonoidal.toMonoidal

/-- `G` carries the braiding of `AlgCat k` to that of `Mon (ModuleCat k)`:
`μ_{A,B} ≫ G (β_ A B) = β_ (G A) (G B) ≫ μ_{B,A}`. On the underlying modules both sides send
`a ⊗ b` to `b ⊗ a` (`inverse_map_braiding_hom_hom`, `Mon.braiding_hom_hom`). -/
theorem inverse_braided (A B : AlgCat.{u} k) :
    Functor.LaxMonoidal.μ inverse A B ≫ inverse.map (β_ A B).hom =
      (β_ (inverse.obj A) (inverse.obj B)).hom ≫ Functor.LaxMonoidal.μ inverse B A :=
  Mon.Hom.ext' (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)` is a strong symmetric (braided) monoidal functor:
the strong monoidal functor `inverseMonoidal` together with the braiding equation `inverse_braided`.
Both categories are symmetric (`AlgCat.instSymmetricCategory`, `Mon.instSymmetricCategory`), so
this is the statement that `G` is symmetric monoidal. -/
instance inverseBraided : (inverse (R := k)).Braided where
  braided := inverse_braided

/-- The tensorator `μ_{A,B}` of the monoidal functor `G` has identity underlying linear map. -/
@[simp]
theorem inverse_μ_hom (A B : AlgCat.{u} k) :
    (Functor.LaxMonoidal.μ inverse A B).hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- The inverse tensorator `δ_{A,B}` of the monoidal functor `G` has identity underlying map. -/
@[simp]
theorem inverse_δ_hom (A B : AlgCat.{u} k) :
    (Functor.OplaxMonoidal.δ inverse A B).hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- The unit constraint `ε` of the monoidal functor `G` has identity underlying linear map. -/
@[simp]
theorem inverse_ε_hom :
    (Functor.LaxMonoidal.ε (inverse (R := k))).hom = 𝟙 (𝟙_ (ModuleCat.{u} k)) := rfl

/-- The inverse unit constraint `η` of the monoidal functor `G` has identity underlying map. -/
@[simp]
theorem inverse_η_hom :
    (Functor.OplaxMonoidal.η (inverse (R := k))).hom = 𝟙 (𝟙_ (ModuleCat.{u} k)) := rfl

/-- The monoidal constraint of `G` as Mathlib's `Functor.Monoidal.μIso` is `inverseμIso`. -/
theorem inverse_μIso (A B : AlgCat.{u} k) :
    Functor.Monoidal.μIso inverse A B = inverseμIso A B := rfl

/-- The unit constraint of `G` as Mathlib's `Functor.Monoidal.εIso` is `inverseεIso`. -/
theorem inverse_εIso : Functor.Monoidal.εIso (inverse (R := k)) = inverseεIso := rfl

end MonoidalFunctor

end

end Cattrace.Bimod
