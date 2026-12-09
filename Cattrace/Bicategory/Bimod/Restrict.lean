import Cattrace.Bicategory.Bimod.ModDoubleCategory
import Cattrace.DoubleCategory.Monoidal

/-!
# Restriction of a bimodule object along monoid homomorphisms

DAG node `def_bimod_restrict`. Source: Shulman, *Constructing symmetric monoidal bicategories*,
`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`, Example 2.4,
lines 251-256: the 2-morphisms of the double category `Mod` are the equivariant bimodule maps over
ring homomorphisms `(f, g)`, of which the restriction `f^* M g^*` is the object-level form;
restriction of scalars is standard and not spelled out there. Mathlib has the one-sided version for
module objects, `CategoryTheory.Mod.scalarRestriction` (`Mathlib/CategoryTheory/Monoidal/Mod.lean`
line 363: the `A`-module `f ⊵ₗ M ≫ γ` of a `B`-module `M` along a monoid morphism `f : A ⟶ B`), and
`ModuleCat.restrictScalars` for rings; nothing two-sided and nothing for `Bimod`.

Let `C` be a monoidal category (`mathlib_monoidal_category`), `A, A', B, B'` monoid objects
(`Mon C`, `mathlib_monoid_object`), `f : A' ⟶ A` and `g : B' ⟶ B` monoid homomorphisms and
`M : Bimod A B` a bimodule object (`mathlib_bimod_bicategory`). The *restricted bimodule*
`Cattrace.Bimod.restrict f g M : Bimod A' B'` has

* the same underlying object `M.X`;
* left action `A'.X ⊗ M.X → A.X ⊗ M.X → M.X`, that is `(f.hom ▷ M.X) ≫ M.actLeft`;
* right action `M.X ⊗ B'.X → M.X ⊗ B.X → M.X`, that is `(M.X ◁ g.hom) ≫ M.actRight`.

The five bimodule axioms follow from those of `M` and from the unit and multiplication equations
of `f` and `g` (`IsMonHom.one_hom`, `IsMonHom.mul_hom`), each a named theorem below
(`restrict_one_actLeft`, `restrict_left_assoc`, `restrict_actRight_one`, `restrict_right_assoc`,
`restrict_middle_assoc`). For `C = ModuleCat k`: `M` with `a' · m · b' := f(a') m g(b')`.

A bimodule map `M ⟶ N` over `(A, B)` is one `restrict f g M ⟶ restrict f g N` over `(A', B')`
with the same underlying map (`restrictHom`), so restriction is a functor
`restrictFunctor f g : Bimod A B ⥤ Bimod A' B'` that is the identity on underlying objects and
maps; restriction along identities is the identity (`restrict_id`, `restrictIdIso`,
`restrictFunctorIdIso`) and along composites the composite (`restrict_comp`, `restrictCompIso`,
`restrictFunctorCompIso`); along isomorphisms of `Mon C` it is an equivalence of categories
(`restrictEquivalence`). A square `α : M → N` of `Mod(C)` over `(u, v)`
(`Cattrace.Bimod.Square`, `lem_mod_double_category_squares`) is also a square
`restrict f g M → restrict f₁ g₁ N` over `(u', v')` whenever `f ≫ u = u' ≫ f₁` and
`g ≫ v = v' ≫ g₁`, with the same underlying map (`Square.restrict`); an invertible square
(`Cattrace.DoubleCategory.SqIso`) restricts to an invertible square (`Square.restrictSqIso`). In
particular restriction along isomorphisms with identity underlying maps (`C = ModuleCat k`, two
monoid structures on one module) changes neither the underlying objects nor the maps of any
square, only the monoid objects they are indexed by.

Finally the tensor product over the middle monoid (`Bimod.tensorBimod`, the `⊙` of
`Bimod.monBicategory`) of two restricted bimodules `restrict f g M ⊙ restrict g h N` is the
coequalizer of the original parallel pair precomposed with `(M.X ◁ g.hom) ▷ N.X`, so it maps
canonically to the restriction `restrict f h (M ⊙ N)` (`restrictTensorBimodHom`, the identity
after the coequalizer projections), and when `g.hom` is an isomorphism this map is an isomorphism
of bimodules (`restrictTensorBimodIso`).

WHY (node `def_bimod_restrict`): `Mod_alg(k)` (`lem_mod_alg_double_category_symmetric_monoidal`)
needs the external tensor product `M ⊠ N ∈ Bimod (G A ⊗ G A') (G B ⊗ G B')`
(`def_bimod_external_tensor`) as a bimodule over `G (A ⊗_k A')` and `G (B ⊗_k B')`, where
`G = inverse : AlgCat k → Mon (ModuleCat k)`: the monoid objects `G (A ⊗_k A')` and `G A ⊗ G A'`
have the same underlying module but different multiplication terms, and are isomorphic in
`Mon (ModuleCat k)` by the monoidal constraint `μ` of `G`, whose underlying map is the identity
(`lem_mon_module_equivalence_algebra_monoidal`); restriction along `μ⁻¹` on both sides is the
bimodule `M ⊗_k N` over the tensor-product algebras, on the nose, and the interchange of
`Mod(ModuleCat k)` is read over the restricted bimodules through `restrictTensorBimodIso`.

## Conventions

Composition is diagrammatic (`f ≫ g` is `f` then `g`), as in Mathlib. A monoid homomorphism
`f : A' ⟶ A` of `Mon C` is used through `f.hom : A'.X ⟶ A.X`; restriction is *along* `f`, from
bimodules over `A` to bimodules over `A'` (contravariant in the monoids, like
`Mod.scalarRestriction`). `restrict` carries `implicit_reducible`, as Mathlib's `tensorBimod` and
the library's `externalTensor` do, so that `rw`/`simp` accept composites that mix
`(restrict f g M).X` and `M.X` (G2's lesson on `externalTensor`).

## Main declarations

* `Cattrace.Bimod.restrict f g M`: the restricted bimodule, with its five axioms as named theorems.
* `Cattrace.Bimod.restrictHom`, `restrictFunctor f g`: restriction on bimodule maps, as a functor.
* `restrict_id`, `restrictIdIso`, `restrictFunctorIdIso`, `restrict_comp`, `restrictCompIso`,
  `restrictFunctorCompIso`, `restrictEquivalence` (unit and counit `restrictInvHomIso`,
  `restrictHomInvIso`): identities, composites, isomorphisms.
* `Cattrace.Bimod.Square.restrict`, `Square.restrictSqIso`: squares and invertible squares of
  `Mod(C)` re-indexed along restrictions.
* `Cattrace.Bimod.restrictTensorBimodHom`, `restrictTensorBimodIso`: the tensor over the middle
  monoid of restricted bimodules against the restriction of the tensor.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-! ## A. The restricted bimodule -/

section Axioms

variable {A B A' B' : Mon C} (f : A' ⟶ A) (g : B' ⟶ B) (M : Bimod A B)

/-- Unit axiom of the restricted left action (`Bimod.one_actLeft`): the unit of `A'` acts
trivially through `f`. Source: `def_bimod_restrict`; as `Mod.scalarRestriction.one_smul`
(`Mod.lean` l. 365): `η ≫ f.hom = η` (`IsMonHom.one_hom`), then `one_actLeft` of `M`. -/
theorem restrict_one_actLeft :
    η[A'.X] ▷ M.X ≫ (f.hom ▷ M.X ≫ M.actLeft) = (λ_ M.X).hom := by
  rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, M.one_actLeft]

/-- Associativity of the restricted left action (`Bimod.left_assoc`). Source:
`def_bimod_restrict`; as `Mod.scalarRestriction.mul_smul` (`Mod.lean` l. 368): `μ ≫ f.hom =
(f.hom ⊗ₘ f.hom) ≫ μ` (`IsMonHom.mul_hom`), `left_assoc` of `M`, then the exchange of `f.hom ▷ _`
with the whiskered action (`whisker_exchange`) and the naturality of the associator. -/
theorem restrict_left_assoc :
    μ[A'.X] ▷ M.X ≫ (f.hom ▷ M.X ≫ M.actLeft) =
      (α_ A'.X A'.X M.X).hom ≫ A'.X ◁ (f.hom ▷ M.X ≫ M.actLeft) ≫ (f.hom ▷ M.X ≫ M.actLeft) := by
  rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, M.left_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  slice_rhs 3 4 => rw [whisker_exchange]
  slice_rhs 2 3 => rw [whisker_exchange]
  slice_rhs 1 2 => rw [← associator_naturality_left]
  slice_rhs 2 3 => rw [← associator_naturality_middle]
  slice_rhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def]
  simp only [Category.assoc]

/-- Unit axiom of the restricted right action (`Bimod.actRight_one`): the unit of `B'` acts
trivially through `g`. Source: `def_bimod_restrict`; `IsMonHom.one_hom` of `g.hom`, then
`actRight_one` of `M`. -/
theorem restrict_actRight_one :
    M.X ◁ η[B'.X] ≫ (M.X ◁ g.hom ≫ M.actRight) = (ρ_ M.X).hom := by
  rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, M.actRight_one]

/-- Associativity of the restricted right action (`Bimod.right_assoc`). Source:
`def_bimod_restrict`; the mirror of `restrict_left_assoc`: `IsMonHom.mul_hom` of `g.hom`,
`right_assoc` of `M`, `whisker_exchange`, the naturality of the inverse associator. -/
theorem restrict_right_assoc :
    M.X ◁ μ[B'.X] ≫ (M.X ◁ g.hom ≫ M.actRight) =
      (α_ M.X B'.X B'.X).inv ≫ (M.X ◁ g.hom ≫ M.actRight) ▷ B'.X ≫
        (M.X ◁ g.hom ≫ M.actRight) := by
  rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp_assoc, M.right_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  slice_rhs 3 4 => rw [← whisker_exchange]
  slice_rhs 2 3 => rw [← whisker_exchange]
  slice_rhs 1 2 => rw [← associator_inv_naturality_right]
  slice_rhs 2 3 => rw [← associator_inv_naturality_middle]
  slice_rhs 1 2 => rw [← whiskerLeft_comp, ← tensorHom_def']
  simp only [Category.assoc]

/-- The two restricted actions commute (`Bimod.middle_assoc`). Source: `def_bimod_restrict`;
`middle_assoc` of `M` after moving `g.hom` past `M.actLeft ▷ _` and `f.hom` past `_ ◁ M.actRight`
(`whisker_exchange`), with the naturality of the associator. -/
theorem restrict_middle_assoc :
    (f.hom ▷ M.X ≫ M.actLeft) ▷ B'.X ≫ (M.X ◁ g.hom ≫ M.actRight) =
      (α_ A'.X M.X B'.X).hom ≫ A'.X ◁ (M.X ◁ g.hom ≫ M.actRight) ≫
        (f.hom ▷ M.X ≫ M.actLeft) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [M.middle_assoc]
  slice_lhs 2 3 => rw [associator_naturality_right]
  slice_lhs 1 2 => rw [associator_naturality_left]
  slice_rhs 3 4 => rw [whisker_exchange]
  slice_rhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc]

/-- The restriction `f^* M g^* : Bimod A' B'` of a bimodule object `M : Bimod A B` along the
monoid homomorphisms `f : A' ⟶ A`, `g : B' ⟶ B` (restriction of scalars on both sides; Shulman
Example 2.4, `smbicat.tex` lines 251-256, the object-level form of his equivariant maps over
`(f, g)`; the two-sided analogue of Mathlib's `Mod.scalarRestriction`; DAG node
`def_bimod_restrict`). Its underlying object is `M.X`; its left action is `f.hom ▷ M.X` followed
by `M.actLeft`, its right action `M.X ◁ g.hom` followed by `M.actRight`; the axioms are the five
theorems above. For `C = ModuleCat k`: `a' · m · b' = f(a') m g(b')`. Restriction along an
isomorphism `e` of `Mon C` is `restrict e.hom e'.hom M`: the same object, the actions composed
with `e.hom.hom ▷ _`, `_ ◁ e'.hom.hom`. -/
@[implicit_reducible, simps]
def restrict : Bimod A' B' where
  X := M.X
  actLeft := f.hom ▷ M.X ≫ M.actLeft
  one_actLeft := restrict_one_actLeft f M
  left_assoc := restrict_left_assoc f M
  actRight := M.X ◁ g.hom ≫ M.actRight
  actRight_one := restrict_actRight_one g M
  right_assoc := restrict_right_assoc g M
  middle_assoc := restrict_middle_assoc f g M

end Axioms

/-! ## B. Restriction on bimodule maps: the functor -/

section Hom

variable {A B A' B' : Mon C} (f : A' ⟶ A) (g : B' ⟶ B) {M N : Bimod A B}

/-- A bimodule map `φ : M ⟶ N` over `(A, B)` is left-equivariant for the restricted actions
along `f` (`Bimod.Hom.left_act_hom`). Source: `def_bimod_restrict` ("with the same underlying
map"); as Mathlib's `Mod.scalarRestriction_hom` (`Mod.lean` l. 387): `left_act_hom` of `φ` and
`whisker_exchange`. -/
theorem restrict_hom_left_act (φ : M ⟶ N) :
    (f.hom ▷ M.X ≫ M.actLeft) ≫ φ.hom = A'.X ◁ φ.hom ≫ (f.hom ▷ N.X ≫ N.actLeft) := by
  simp only [Category.assoc, φ.left_act_hom]
  slice_lhs 1 2 => rw [← whisker_exchange]
  simp only [Category.assoc]

/-- A bimodule map `φ : M ⟶ N` over `(A, B)` is right-equivariant for the restricted actions
along `g` (`Bimod.Hom.right_act_hom`). Source: as `restrict_hom_left_act`. -/
theorem restrict_hom_right_act (φ : M ⟶ N) :
    (M.X ◁ g.hom ≫ M.actRight) ≫ φ.hom = φ.hom ▷ B'.X ≫ (N.X ◁ g.hom ≫ N.actRight) := by
  simp only [Category.assoc, φ.right_act_hom]
  slice_lhs 1 2 => rw [whisker_exchange]
  simp only [Category.assoc]

/-- Restriction of a bimodule map: `φ : M ⟶ N` over `(A, B)` as a map
`restrict f g M ⟶ restrict f g N` over `(A', B')`, with the same underlying morphism
(`def_bimod_restrict`; Mathlib's `Mod.comap` on maps). -/
@[simps]
def restrictHom (φ : M ⟶ N) : restrict f g M ⟶ restrict f g N where
  hom := φ.hom
  left_act_hom := restrict_hom_left_act f φ
  right_act_hom := restrict_hom_right_act g φ

/-- Restriction along `(f, g)` as a functor `Bimod A B ⥤ Bimod A' B'`, the identity on underlying
objects and morphisms (`def_bimod_restrict`; the two-sided `Mod.comap`). -/
@[simps]
def restrictFunctor : Bimod A B ⥤ Bimod A' B' where
  obj := restrict f g
  map := restrictHom f g

end Hom

/-! ## C. Identities, composites, isomorphisms -/

section IdComp

variable {A B A' B' A'' B'' : Mon C}

/-- Restriction along the identities is the identity: `restrict (𝟙 A) (𝟙 B) M = M`
(`def_bimod_restrict`): the actions are `𝟙 ▷ M.X ≫ M.actLeft = M.actLeft` and likewise on the
right. -/
theorem restrict_id (M : Bimod A B) : restrict (𝟙 A) (𝟙 B) M = M := by
  obtain ⟨X, l, _, _, r, _, _, _⟩ := M
  simp only [restrict, Mon.id_hom', id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- Restriction along the identities is the identity, as an isomorphism of bimodules with
underlying morphism `𝟙 M.X` (the form the library uses: no transport along `restrict_id`). -/
@[simps!]
def restrictIdIso (M : Bimod A B) : restrict (𝟙 A) (𝟙 B) M ≅ M :=
  _root_.Bimod.isoOfIso (Iso.refl M.X) (by simp) (by simp)

/-- Restriction along a composite is the composite of the restrictions:
`restrict f' g' (restrict f g M) = restrict (f' ≫ f) (g' ≫ g) M` for `f' : A'' ⟶ A'`,
`f : A' ⟶ A` (`def_bimod_restrict`): `comp_whiskerRight` and `whiskerLeft_comp`. -/
theorem restrict_comp (f : A' ⟶ A) (g : B' ⟶ B) (f' : A'' ⟶ A') (g' : B'' ⟶ B')
    (M : Bimod A B) :
    restrict f' g' (restrict f g M) = restrict (f' ≫ f) (g' ≫ g) M := by
  obtain ⟨X, l, _, _, r, _, _, _⟩ := M
  simp only [restrict, Mon.comp_hom', comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- Restriction along a composite is the composite of the restrictions, as an isomorphism of
bimodules with underlying morphism `𝟙 M.X`. -/
@[simps!]
def restrictCompIso (f : A' ⟶ A) (g : B' ⟶ B) (f' : A'' ⟶ A') (g' : B'' ⟶ B') (M : Bimod A B) :
    restrict f' g' (restrict f g M) ≅ restrict (f' ≫ f) (g' ≫ g) M :=
  _root_.Bimod.isoOfIso (Iso.refl M.X) (by simp) (by simp)

/-- The functor of restriction along identities is isomorphic to the identity functor
(`def_bimod_restrict`, "restriction along identities is the identity"). -/
@[simps!]
def restrictFunctorIdIso : restrictFunctor (𝟙 A) (𝟙 B) ≅ 𝟭 (Bimod A B) :=
  NatIso.ofComponents restrictIdIso (fun φ => _root_.Bimod.hom_ext _ _
    ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm))

/-- The composite of two restriction functors is isomorphic to the restriction along the
composite (`def_bimod_restrict`, "along composites the composite"). -/
@[simps!]
def restrictFunctorCompIso (f : A' ⟶ A) (g : B' ⟶ B) (f' : A'' ⟶ A') (g' : B'' ⟶ B') :
    restrictFunctor f g ⋙ restrictFunctor f' g' ≅ restrictFunctor (f' ≫ f) (g' ≫ g) :=
  NatIso.ofComponents (restrictCompIso f g f' g') (fun φ => _root_.Bimod.hom_ext _ _
    ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm))

/-- Restricting along `e.hom` and then along `e.inv` gives back `M`, with underlying morphism
`𝟙 M.X` (`e.inv ≫ e.hom = 𝟙`): the unit of `restrictEquivalence`. -/
@[simps!]
def restrictInvHomIso (e : A' ≅ A) (e' : B' ≅ B) (M : Bimod A B) :
    restrict e.inv e'.inv (restrict e.hom e'.hom M) ≅ M :=
  _root_.Bimod.isoOfIso (Iso.refl M.X)
    (by
      simp only [restrict_actLeft, restrict_X, Iso.refl_hom, Category.comp_id, whiskerLeft_id,
        Category.id_comp, ← comp_whiskerRight_assoc, ← Mon.comp_hom', Iso.inv_hom_id, Mon.id_hom',
        id_whiskerRight])
    (by
      simp only [restrict_actRight, restrict_X, Iso.refl_hom, Category.comp_id, id_whiskerRight,
        Category.id_comp, ← whiskerLeft_comp_assoc, ← Mon.comp_hom', Iso.inv_hom_id, Mon.id_hom',
        whiskerLeft_id])

/-- Restricting along `e.inv` and then along `e.hom` gives back `N`, with underlying morphism
`𝟙 N.X` (`e.hom ≫ e.inv = 𝟙`): the counit of `restrictEquivalence`. -/
@[simps!]
def restrictHomInvIso (e : A' ≅ A) (e' : B' ≅ B) (N : Bimod A' B') :
    restrict e.hom e'.hom (restrict e.inv e'.inv N) ≅ N :=
  _root_.Bimod.isoOfIso (Iso.refl N.X)
    (by
      simp only [restrict_actLeft, restrict_X, Iso.refl_hom, Category.comp_id, whiskerLeft_id,
        Category.id_comp, ← comp_whiskerRight_assoc, ← Mon.comp_hom', Iso.hom_inv_id, Mon.id_hom',
        id_whiskerRight])
    (by
      simp only [restrict_actRight, restrict_X, Iso.refl_hom, Category.comp_id, id_whiskerRight,
        Category.id_comp, ← whiskerLeft_comp_assoc, ← Mon.comp_hom', Iso.hom_inv_id, Mon.id_hom',
        whiskerLeft_id])

/-- Restriction along isomorphisms `e : A' ≅ A`, `e' : B' ≅ B` of `Mon C` is an equivalence of
categories `Bimod A B ≌ Bimod A' B'`, with inverse the restriction along `e.inv`, `e'.inv`; both
functors and both unit isomorphisms are the identity on underlying objects and morphisms
(`def_bimod_restrict`: restriction along isomorphisms "changes neither the underlying objects nor
the maps"). -/
noncomputable def restrictEquivalence (e : A' ≅ A) (e' : B' ≅ B) : Bimod A B ≌ Bimod A' B' :=
  CategoryTheory.Equivalence.mk (restrictFunctor e.hom e'.hom) (restrictFunctor e.inv e'.inv)
    (NatIso.ofComponents (fun M => (restrictInvHomIso e e' M).symm) (fun φ =>
      _root_.Bimod.hom_ext _ _ ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm)))
    (NatIso.ofComponents (restrictHomInvIso e e') (fun φ =>
      _root_.Bimod.hom_ext _ _ ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm)))

end IdComp

/-! ## D. Squares of `Mod(C)` along restrictions -/

section Square

variable {A B A' B' A₁ B₁ A₁' B₁' : Mon C} {M : Bimod A B} {N : Bimod A₁ B₁}

/-- A square `α : M → N` over `(u, v)` is left-equivariant from `restrict f g M` to
`restrict f₁ g₁ N` over `u'` when `f ≫ u = u' ≫ f₁` (`def_bimod_restrict`, "equivariance along
the composites"): `f ▷ M.X ≫ (u ⊗ₘ α) = (f ≫ u) ⊗ₘ α = (u' ≫ f₁) ⊗ₘ α = (u' ⊗ₘ α) ≫ f₁ ▷ N.X`
by `tensorHom_comp_tensorHom`. -/
theorem Square.restrict_left_act {u : A ⟶ A₁} {v : B ⟶ B₁} (α : Square u v M N)
    {f : A' ⟶ A} {f₁ : A₁' ⟶ A₁} {u' : A' ⟶ A₁'} (hu : f ≫ u = u' ≫ f₁) :
    (f.hom ▷ M.X ≫ M.actLeft) ≫ α.hom = (u'.hom ⊗ₘ α.hom) ≫ (f₁.hom ▷ N.X ≫ N.actLeft) := by
  simp only [Category.assoc]
  rw [α.left_act_hom]
  slice_lhs 1 2 => rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
    ← Mon.comp_hom', hu, Mon.comp_hom']
  slice_rhs 1 2 => rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- A square `α : M → N` over `(u, v)` is right-equivariant from `restrict f g M` to
`restrict f₁ g₁ N` over `v'` when `g ≫ v = v' ≫ g₁`. Source: as `Square.restrict_left_act`. -/
theorem Square.restrict_right_act {u : A ⟶ A₁} {v : B ⟶ B₁} (α : Square u v M N)
    {g : B' ⟶ B} {g₁ : B₁' ⟶ B₁} {v' : B' ⟶ B₁'} (hv : g ≫ v = v' ≫ g₁) :
    (M.X ◁ g.hom ≫ M.actRight) ≫ α.hom = (α.hom ⊗ₘ v'.hom) ≫ (N.X ◁ g₁.hom ≫ N.actRight) := by
  simp only [Category.assoc]
  rw [α.right_act_hom]
  slice_lhs 1 2 => rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    ← Mon.comp_hom', hv, Mon.comp_hom']
  slice_rhs 1 2 => rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- A square `α : M → N` of `Mod(C)` over `(u : A ⟶ A₁, v : B ⟶ B₁)`, re-indexed along
restrictions: it is a square `restrict f g M → restrict f₁ g₁ N` over `(u', v')` whenever
`f ≫ u = u' ≫ f₁` and `g ≫ v = v' ≫ g₁`, with the same underlying morphism `α.hom`
(`def_bimod_restrict`, "a square ... is also a square `f^*M g^* → f₁^*N g₁^*` over `(u', v')`").
The boundary `(u', v')` is given with the proofs, as `Square.vcomp` does, so that no square is
transported along an equality of boundaries. -/
@[simps]
def Square.restrict {u : A ⟶ A₁} {v : B ⟶ B₁} (α : Square u v M N)
    {f : A' ⟶ A} {g : B' ⟶ B} {f₁ : A₁' ⟶ A₁} {g₁ : B₁' ⟶ B₁} {u' : A' ⟶ A₁'} {v' : B' ⟶ B₁'}
    (hu : f ≫ u = u' ≫ f₁) (hv : g ≫ v = v' ≫ g₁) :
    Square u' v' (Cattrace.Bimod.restrict f g M) (Cattrace.Bimod.restrict f₁ g₁ N) where
  hom := α.hom
  left_act_hom := α.restrict_left_act hu
  right_act_hom := α.restrict_right_act hv

/-- The inverse boundary condition: `f ≫ e.hom = ε.hom ≫ f₁` gives `f₁ ≫ e.inv = ε.inv ≫ f`
(the condition for `Square.restrict` on the inverse square of a `SqIso`). -/
theorem restrict_inv_boundary {e : A ≅ A₁} {f : A' ⟶ A} {f₁ : A₁' ⟶ A₁} {ε : A' ≅ A₁'}
    (hu : f ≫ e.hom = ε.hom ≫ f₁) : f₁ ≫ e.inv = ε.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An invertible square of `Mod(C)` (`Cattrace.DoubleCategory.SqIso` over `e : A ≅ A₁`,
`e' : B ≅ B₁`, such as `Square.sqIsoOfIso`) re-indexed along restrictions: for `f : A' ⟶ A`,
`f₁ : A₁' ⟶ A₁`, `ε : A' ≅ A₁'` with `f ≫ e.hom = ε.hom ≫ f₁` (and likewise `g, g₁, ε'`), an
invertible square over `(ε, ε')` between `restrict f g M` and `restrict f₁ g₁ N`, with the same
underlying morphisms (`def_bimod_restrict`: restriction along isomorphisms with identity
underlying maps "changes neither the underlying objects nor the maps of any square"). Both
squares are `Square.restrict`; the inverse laws are those of `s` (`Square.ext`). -/
def Square.restrictSqIso {e : A ≅ A₁} {e' : B ≅ B₁}
    (s : DoubleCategory.SqIso (D₀ := Mon C) e e' (ModHor.of M) (ModHor.of N))
    {f : A' ⟶ A} {g : B' ⟶ B} {f₁ : A₁' ⟶ A₁} {g₁ : B₁' ⟶ B₁} (ε : A' ≅ A₁') (ε' : B' ≅ B₁')
    (hu : f ≫ e.hom = ε.hom ≫ f₁) (hv : g ≫ e'.hom = ε'.hom ≫ g₁) :
    DoubleCategory.SqIso (D₀ := Mon C) ε ε' (ModHor.of (Cattrace.Bimod.restrict f g M))
      (ModHor.of (Cattrace.Bimod.restrict f₁ g₁ N)) where
  hom := Square.restrict s.hom hu hv
  inv := Square.restrict s.inv (restrict_inv_boundary hu) (restrict_inv_boundary hv)
  hom_inv_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    have h : (Square.vcomp s.hom s.inv e.hom_inv_id e'.hom_inv_id).hom = (Square.id M).hom :=
      congrArg Square.hom s.hom_inv_id
    exact h
  inv_hom_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    have h : (Square.vcomp s.inv s.hom e.inv_hom_id e'.inv_hom_id).hom = (Square.id N).hom :=
      congrArg Square.hom s.inv_hom_id
    exact h

@[simp] theorem Square.restrictSqIso_hom_hom {e : A ≅ A₁} {e' : B ≅ B₁}
    (s : DoubleCategory.SqIso (D₀ := Mon C) e e' (ModHor.of M) (ModHor.of N))
    {f : A' ⟶ A} {g : B' ⟶ B} {f₁ : A₁' ⟶ A₁} {g₁ : B₁' ⟶ B₁} (ε : A' ≅ A₁') (ε' : B' ≅ B₁')
    (hu : f ≫ e.hom = ε.hom ≫ f₁) (hv : g ≫ e'.hom = ε'.hom ≫ g₁) :
    (Square.restrictSqIso s ε ε' hu hv).hom.hom = s.hom.hom := rfl

@[simp] theorem Square.restrictSqIso_inv_hom {e : A ≅ A₁} {e' : B ≅ B₁}
    (s : DoubleCategory.SqIso (D₀ := Mon C) e e' (ModHor.of M) (ModHor.of N))
    {f : A' ⟶ A} {g : B' ⟶ B} {f₁ : A₁' ⟶ A₁} {g₁ : B₁' ⟶ B₁} (ε : A' ≅ A₁') (ε' : B' ≅ B₁')
    (hu : f ≫ e.hom = ε.hom ≫ f₁) (hv : g ≫ e'.hom = ε'.hom ≫ g₁) :
    (Square.restrictSqIso s ε ε' hu hv).inv.hom = s.inv.hom := rfl

end Square

/-! ## E. The tensor over the middle monoid of restricted bimodules -/

section TensorBimod

variable {A B D A' B' D' : Mon C} (f : A' ⟶ A) (g : B' ⟶ B) (h : D' ⟶ D)
  (M : Bimod A B) (N : Bimod B D)

/-- The first leg of the parallel pair defining `restrict f g M ⊙ restrict g h N` is the first leg
of the pair defining `M ⊙ N` precomposed with `(M.X ◁ g.hom) ▷ N.X`. -/
theorem restrict_tensorBimod_pair_fst :
    (restrict f g M).actRight ▷ (restrict g h N).X =
      (M.X ◁ g.hom) ▷ N.X ≫ M.actRight ▷ N.X := by
  show (M.X ◁ g.hom ≫ M.actRight) ▷ N.X = _
  rw [comp_whiskerRight]

/-- The second leg of the parallel pair defining `restrict f g M ⊙ restrict g h N` is the second
leg of the pair defining `M ⊙ N` precomposed with `(M.X ◁ g.hom) ▷ N.X`
(`associator_naturality_middle`). -/
theorem restrict_tensorBimod_pair_snd :
    (α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
        (restrict f g M).X ◁ (restrict g h N).actLeft =
      (M.X ◁ g.hom) ▷ N.X ≫ ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) := by
  show (α_ M.X B'.X N.X).hom ≫ M.X ◁ (g.hom ▷ N.X ≫ N.actLeft) = _
  rw [whiskerLeft_comp, ← associator_naturality_middle_assoc]

variable [HasCoequalizers C]

/-- The coequalizer projection of `M ⊙ N` coequalizes the parallel pair of
`restrict f g M ⊙ restrict g h N` (both legs factor through the original pair,
`restrict_tensorBimod_pair_fst/snd`, and `coequalizer.condition`). -/
theorem restrict_tensorBimod_desc_condition :
    (restrict f g M).actRight ▷ (restrict g h N).X ≫
        coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) =
      ((α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
          (restrict f g M).X ◁ (restrict g h N).actLeft) ≫
        coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) := by
  rw [restrict_tensorBimod_pair_fst, restrict_tensorBimod_pair_snd, Category.assoc,
    Category.assoc, coequalizer.condition]

/-- When `g.hom` is an isomorphism, the coequalizer projection of
`restrict f g M ⊙ restrict g h N` coequalizes the parallel pair of `M ⊙ N`: cancel the
isomorphism `(M.X ◁ g.hom) ▷ N.X` and use the coequalizer condition of the restricted pair. -/
theorem restrict_tensorBimod_inv_condition [IsIso g.hom] :
    M.actRight ▷ N.X ≫
        coequalizer.π ((restrict f g M).actRight ▷ (restrict g h N).X)
          ((α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
            (restrict f g M).X ◁ (restrict g h N).actLeft) =
      ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) ≫
        coequalizer.π ((restrict f g M).actRight ▷ (restrict g h N).X)
          ((α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
            (restrict f g M).X ◁ (restrict g h N).actLeft) := by
  rw [← cancel_epi ((M.X ◁ g.hom) ▷ N.X), ← Category.assoc, ← restrict_tensorBimod_pair_fst,
    ← Category.assoc, ← restrict_tensorBimod_pair_snd]
  exact coequalizer.condition _ _

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The underlying morphism of `restrictTensorBimodHom`: the map of coequalizers induced by the
identity of `M.X ⊗ N.X` (`coequalizer.desc` of the projection of `M ⊙ N`). -/
noncomputable def restrictTensorBimodHomAux :
    ((restrict f g M).tensorBimod (restrict g h N)).X ⟶ (M.tensorBimod N).X :=
  coequalizer.desc (coequalizer.π _ _) (restrict_tensorBimod_desc_condition f g h M N)

/-- `restrictTensorBimodHomAux` is the identity after the coequalizer projections. -/
@[reassoc (attr := simp)]
theorem π_restrictTensorBimodHomAux :
    coequalizer.π ((restrict f g M).actRight ▷ (restrict g h N).X)
        ((α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
          (restrict f g M).X ◁ (restrict g h N).actLeft) ≫
        restrictTensorBimodHomAux f g h M N =
      coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) :=
  coequalizer.π_desc _ _

/-- `restrictTensorBimodHomAux` is left-equivariant for the left actions of
`restrict f g M ⊙ restrict g h N` and of `restrict f h (M ⊙ N)`: checked after the epimorphism
`A'.X ◁ π` (`TensorBimod.whiskerLeft_π_actLeft`, `whisker_exchange`,
`associator_inv_naturality_left`). -/
theorem restrictTensorBimodHomAux_left_act :
    ((restrict f g M).tensorBimod (restrict g h N)).actLeft ≫ restrictTensorBimodHomAux f g h M N =
      A'.X ◁ restrictTensorBimodHomAux f g h M N ≫ (restrict f h (M.tensorBimod N)).actLeft := by
  refine (cancel_epi ((tensorLeft _).map (coequalizer.π _ _))).1 ?_
  dsimp only [curriedTensor_obj_map, _root_.Bimod.tensorBimod_actLeft]
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft]
  slice_lhs 3 4 => rw [π_restrictTensorBimodHomAux]
  slice_rhs 1 2 => rw [← whiskerLeft_comp, π_restrictTensorBimodHomAux]
  dsimp only [restrict_actLeft, restrict_X, _root_.Bimod.tensorBimod_X,
    _root_.Bimod.tensorBimod_actLeft]
  slice_rhs 1 2 => rw [whisker_exchange]
  slice_rhs 2 3 => rw [_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft]
  slice_rhs 1 2 => rw [associator_inv_naturality_left]
  simp only [comp_whiskerRight, Category.assoc]

/-- `restrictTensorBimodHomAux` is right-equivariant for the right actions of
`restrict f g M ⊙ restrict g h N` and of `restrict f h (M ⊙ N)`: checked after the epimorphism
`π ▷ D'.X` (`TensorBimod.π_tensor_id_actRight`, `whisker_exchange`,
`associator_naturality_right`). -/
theorem restrictTensorBimodHomAux_right_act :
    ((restrict f g M).tensorBimod (restrict g h N)).actRight ≫
        restrictTensorBimodHomAux f g h M N =
      restrictTensorBimodHomAux f g h M N ▷ D'.X ≫ (restrict f h (M.tensorBimod N)).actRight := by
  refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app, _root_.Bimod.tensorBimod_actRight]
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.π_tensor_id_actRight]
  slice_lhs 3 4 => rw [π_restrictTensorBimodHomAux]
  slice_rhs 1 2 => rw [← comp_whiskerRight, π_restrictTensorBimodHomAux]
  dsimp only [restrict_actRight, restrict_X, _root_.Bimod.tensorBimod_X,
    _root_.Bimod.tensorBimod_actRight]
  slice_rhs 1 2 => rw [← whisker_exchange]
  slice_rhs 2 3 => rw [_root_.Bimod.TensorBimod.π_tensor_id_actRight]
  slice_rhs 1 2 => rw [associator_naturality_right]
  simp only [whiskerLeft_comp, Category.assoc]

/-- The canonical bimodule map `restrict f g M ⊙ restrict g h N ⟶ restrict f h (M ⊙ N)` over
`(A', D')`: the identity of `M.X ⊗ N.X` descended to the coequalizers
(`def_bimod_restrict`, the note's `restrict_tensorBimod`: the tensor over the middle monoid of
restricted bimodules against the restriction of the tensor; equivariant by
`restrictTensorBimodHomAux_left_act`/`right_act`). -/
@[simps]
noncomputable def restrictTensorBimodHom :
    (restrict f g M).tensorBimod (restrict g h N) ⟶ restrict f h (M.tensorBimod N) where
  hom := restrictTensorBimodHomAux f g h M N
  left_act_hom := restrictTensorBimodHomAux_left_act f g h M N
  right_act_hom := restrictTensorBimodHomAux_right_act f g h M N

section Iso

variable [IsIso g.hom]

/-- The inverse of `restrictTensorBimodHomAux` when `g.hom` is an isomorphism: the projection of
`restrict f g M ⊙ restrict g h N` descended along the coequalizer of `M ⊙ N`. -/
noncomputable def restrictTensorBimodInvAux :
    (M.tensorBimod N).X ⟶ ((restrict f g M).tensorBimod (restrict g h N)).X :=
  coequalizer.desc (coequalizer.π _ _) (restrict_tensorBimod_inv_condition f g h M N)

/-- `restrictTensorBimodInvAux` is the identity after the coequalizer projections. -/
@[reassoc (attr := simp)]
theorem π_restrictTensorBimodInvAux :
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) ≫
        restrictTensorBimodInvAux f g h M N =
      coequalizer.π ((restrict f g M).actRight ▷ (restrict g h N).X)
        ((α_ (restrict f g M).X B'.X (restrict g h N).X).hom ≫
          (restrict f g M).X ◁ (restrict g h N).actLeft) :=
  coequalizer.π_desc _ _

/-- When `g.hom` is an isomorphism, `restrict f g M ⊙ restrict g h N` and `M ⊙ N` are the same
coequalizer: the two descended identities are inverse (`coequalizer.hom_ext`). -/
@[simps]
noncomputable def restrictTensorBimodXIso :
    ((restrict f g M).tensorBimod (restrict g h N)).X ≅ (M.tensorBimod N).X where
  hom := restrictTensorBimodHomAux f g h M N
  inv := restrictTensorBimodInvAux f g h M N
  hom_inv_id := by
    apply coequalizer.hom_ext
    rw [π_restrictTensorBimodHomAux_assoc, π_restrictTensorBimodInvAux]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply coequalizer.hom_ext
    rw [π_restrictTensorBimodInvAux_assoc, π_restrictTensorBimodHomAux]
    exact (Category.comp_id _).symm

/-- When the middle restriction is along a monoid homomorphism `g` whose underlying morphism is
an isomorphism (in `Mod_alg(k)`: the constraint `μ⁻¹` of `G`, of identity underlying map), the
tensor over the middle monoid of the restricted bimodules is the restriction of the tensor:
`restrict f g M ⊙ restrict g h N ≅ restrict f h (M ⊙ N)`, an isomorphism of bimodules over
`(A', D')` that is the identity after the coequalizer projections (`def_bimod_restrict`, the
note's `restrict_tensorBimod`; needed by the interchange of
`lem_mod_alg_double_category_symmetric_monoidal`). Its forward map is `restrictTensorBimodHom`. -/
noncomputable def restrictTensorBimodIso :
    (restrict f g M).tensorBimod (restrict g h N) ≅ restrict f h (M.tensorBimod N) :=
  _root_.Bimod.isoOfIso (restrictTensorBimodXIso f g h M N)
    (restrictTensorBimodHomAux_left_act f g h M N) (restrictTensorBimodHomAux_right_act f g h M N)

@[simp] theorem restrictTensorBimodIso_hom :
    (restrictTensorBimodIso f g h M N).hom = restrictTensorBimodHom f g h M N := rfl

@[simp] theorem restrictTensorBimodIso_inv_hom :
    (restrictTensorBimodIso f g h M N).inv.hom = restrictTensorBimodInvAux f g h M N := rfl

end Iso

end TensorBimod

end Cattrace.Bimod
