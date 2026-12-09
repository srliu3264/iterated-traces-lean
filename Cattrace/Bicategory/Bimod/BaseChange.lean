import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The base-change bimodules of a monoid homomorphism

Let `C` be a monoidal category, `A`, `B` monoid objects of `C` (Mathlib's `Mon C`) and
`f : A ⟶ B` a morphism of monoids (Mathlib's `IsMonHom f` on `f : A.X ⟶ B.X`). The two
*base-change bimodules* of `f` are the object `B` made into a bimodule through `f` on one side:

* `_A B_B ∈ Bimod A B` (`Cattrace.Bimod.baseChangeLeft f`): underlying object `B.X`, left action
  `A ⊗ B → B ⊗ B → B` (`f ▷ B.X`, then the multiplication `μ` of `B`), right action the
  multiplication of `B`;
* `_B B_A ∈ Bimod B A` (`Cattrace.Bimod.baseChangeRight f`): underlying object `B.X`, left action
  the multiplication of `B`, right action `B ⊗ A → B ⊗ B → B` (`B.X ◁ f`, then `μ`).

Their bimodule axioms are the unit and associativity of `B` (`MonObj.one_mul`, `MonObj.mul_one`,
`MonObj.mul_assoc`) and the monoid-map equations of `f` (`IsMonHom.one_hom`, `IsMonHom.mul_hom`).
For `f = 𝟙 A` both are the regular bimodule `U_A = _A A_A` (`Bimod.regular A`):
`Cattrace.Bimod.baseChangeLeft_id`, `Cattrace.Bimod.baseChangeRight_id`.

Source: Shulman, *Constructing symmetric monoidal bicategories*, Examples 3.6
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex` lines 681-684;
PDF `1004.0993.pdf`, text `1004.0993.txt` line 424): "In `Mod`, the companion of a ring homomorphism
`f : A → B` is `B` regarded as an `A`-`B`-bimodule via `f` on the left, and dually for its conjoint."
The paper (Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`) uses the enriched
version, Definition `defn:base_change` (line 523) in Section 8, and says of its double category at
line 2407: "The companions and conjoints are the base change objects of `defn:base_change`."
DAG node: `dag/nodes/def_bimod_base_change.json`.

In the double category `Mod(C)` of monoids, monoid maps, bimodules and equivariant maps
(`def_mod_double_category`), `_A B_B` is the companion `f̂` and `_B B_A` the conjoint `f̌` of the
vertical morphism `f` (`lem_mod_double_category_fibrant`). For `C = ModuleCat k` and a `k`-algebra
map `f : A → B`, `_A B_B` is `B` with `a · b · b' := f(a) b b'` (the one-sided version is Mathlib's
`ModuleCat.restrictScalars f`; for module objects along a monoid map, `Mod.scalarRestriction`, also
one-sided; Mathlib has no bimodule version, which is what this module adds). When `f` is an
isomorphism of `k`-algebras these are the structure 1-cells of the symmetric monoidal structure of
`Morita k` (`thm_morita_symmetric_monoidal`, `shulman_symmetric_5_1`): the associator along
`Algebra.TensorProduct.assoc`, the unitors along `lid` and `rid`, the braiding along `comm`, with
adjoint inverses the conjoints.

## Conventions

Composition is written in diagrammatic order (`f ≫ g` is first `f`, then `g`), as in Mathlib; the
left action of a bimodule `M ∈ Bimod A B` is `actLeft : A.X ⊗ M.X ⟶ M.X` and the right action
`actRight : M.X ⊗ B.X ⟶ M.X`, as in `Mathlib.CategoryTheory.Monoidal.Bimod`. In the bicategory
`Bimod.monBicategory` the horizontal composite `M ⊙ N = M ≫ N` is the tensor over the middle monoid,
for `M : A ⟶ B` then `N : B ⟶ C`. No coequalizers are needed to state the definitions of this
module: `Bimod A B` itself needs only the monoidal structure of `C`.

The morphism of monoids is taken in its primitive form, `f : A.X ⟶ B.X` with `[IsMonHom f]`, as
Mathlib's `Mod.scalarRestriction` does; a morphism `f : A ⟶ B` of the category `Mon C` is used
through `f.hom`, whose `IsMonHom` instance Mathlib provides (`Mon.Hom.isMonHom_hom`).
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable {A B : Mon C}

/-- The base-change bimodule `_A B_B ∈ Bimod A B` of a morphism of monoids `f : A ⟶ B` in a
monoidal category `C`: the object `B.X` with left `A`-action `A ⊗ B → B ⊗ B → B` through `f`
(`f ▷ B.X ≫ μ`) and right `B`-action the multiplication `μ` of `B`. In Shulman's `Mod` this is the
companion `f̂` of `f`: "the companion of a ring homomorphism `f : A → B` is `B` regarded as an
`A`-`B`-bimodule via `f` on the left" (Shulman, *Constructing symmetric monoidal bicategories*,
Examples 3.6, `smbicat.tex` lines 681-684; the paper's `defn:base_change`, `iterated_traces.tex`
line 523, and line 2407). For `k`-algebras: `B` with `a · b · b' = f(a) b b'`. For `f = 𝟙 A` it is the
regular bimodule (`Cattrace.Bimod.baseChangeLeft_id`). DAG node `def_bimod_base_change`.

The bimodule axioms: `one_actLeft` is `IsMonHom.one_hom` and `MonObj.one_mul`; `left_assoc` is
`IsMonHom.mul_hom`, `MonObj.mul_assoc`, the naturality of the associator and the exchange law of
whiskerings; `actRight_one` and `right_assoc` are `MonObj.mul_one` and `MonObj.mul_assoc`;
`middle_assoc` is `MonObj.mul_assoc` with the naturality of the associator and the exchange law. -/
@[simps]
def baseChangeLeft (f : A.X ⟶ B.X) [IsMonHom f] : Bimod A B where
  X := B.X
  actLeft := f ▷ B.X ≫ μ
  one_actLeft := by
    rw [← Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom, MonObj.one_mul]
  left_assoc := by
    rw [← Category.assoc, ← comp_whiskerRight, IsMonHom.mul_hom, comp_whiskerRight,
      Category.assoc, MonObj.mul_assoc, tensorHom_def, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc, whiskerLeft_comp,
      Category.assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  actRight := μ
  actRight_one := MonObj.mul_one B.X
  right_assoc := MonObj.mul_assoc_flip B.X
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]

/-- The base-change bimodule `_B B_A ∈ Bimod B A` of a morphism of monoids `f : A ⟶ B` in a
monoidal category `C`: the object `B.X` with left `B`-action the multiplication `μ` of `B` and right
`A`-action `B ⊗ A → B ⊗ B → B` through `f` (`B.X ◁ f ≫ μ`). In Shulman's `Mod` this is the conjoint
`f̌` of `f`, "dually" to the companion (Shulman, *Constructing symmetric monoidal bicategories*,
Examples 3.6, `smbicat.tex` lines 681-684; the paper's `defn:base_change`, `iterated_traces.tex`
line 523, and line 2407). For `k`-algebras: `B` with `b · b' · a = b b' f(a)`. For `f = 𝟙 A` it is the
regular bimodule (`Cattrace.Bimod.baseChangeRight_id`). DAG node `def_bimod_base_change`.

The bimodule axioms are those of `Cattrace.Bimod.baseChangeLeft` with the two sides exchanged:
`one_actLeft` and `left_assoc` are `MonObj.one_mul` and `MonObj.mul_assoc`; `actRight_one` is
`IsMonHom.one_hom` and `MonObj.mul_one`; `right_assoc` is `IsMonHom.mul_hom`, `MonObj.mul_assoc`
(flipped), the naturality of the associator and the exchange law of whiskerings; `middle_assoc` is
`MonObj.mul_assoc` with the naturality of the associator and the exchange law. -/
@[simps]
def baseChangeRight (f : A.X ⟶ B.X) [IsMonHom f] : Bimod B A where
  X := B.X
  actLeft := μ
  one_actLeft := MonObj.one_mul B.X
  left_assoc := MonObj.mul_assoc B.X
  actRight := B.X ◁ f ≫ μ
  actRight_one := by
    rw [← Category.assoc, ← whiskerLeft_comp, IsMonHom.one_hom, MonObj.mul_one]
  right_assoc := by
    rw [← Category.assoc, ← whiskerLeft_comp, IsMonHom.mul_hom, whiskerLeft_comp,
      Category.assoc, MonObj.mul_assoc_flip, tensorHom_def, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
  middle_assoc := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
      whiskerLeft_comp, Category.assoc]

/-- For `f = 𝟙 A` the base-change bimodule `_A A_A` is the regular bimodule `U_A`
(`Bimod.regular A`): the node's "for `f = 1_A` both are the regular bimodule `U_A`". -/
theorem baseChangeLeft_id : baseChangeLeft (𝟙 A.X) = Bimod.regular A := by
  simp [baseChangeLeft, Bimod.regular]

/-- For `f = 𝟙 A` the base-change bimodule `_A A_A` is the regular bimodule `U_A`
(`Bimod.regular A`): the node's "for `f = 1_A` both are the regular bimodule `U_A`". -/
theorem baseChangeRight_id : baseChangeRight (𝟙 A.X) = Bimod.regular A := by
  simp [baseChangeRight, Bimod.regular]

end Cattrace.Bimod
