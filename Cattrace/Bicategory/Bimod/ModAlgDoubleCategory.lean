import Cattrace.DoubleCategory.Induced
import Cattrace.DoubleCategory.InducedFibrant
import Cattrace.Bicategory.Bimod.ModDoubleCategory
import Cattrace.Bicategory.Bimod.ModFibrant
import Cattrace.Bicategory.Bimod.ModuleCatColimits
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# The double category `Mod_alg(k)` of `k`-algebras, algebra homomorphisms, bimodules and equivariant maps

DAG node `def_mod_alg_double_category`. Source: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.4, lines
251-256 ("The double category `Mod` has as objects rings, as 1-morphisms ring homomorphisms, as 1-cells
bimodules, and as 2-morphisms equivariant bimodule maps. Its horizontal bicategory `H(Mod)` is the usual
bicategory of rings and bimodules"), with rings the case `k = ℤ`; the paper `iterated_traces.tex`,
lines 278-283 and 983 (the Morita bicategory of `k`-algebras and bimodules and its tensor product); the
`k`-algebra form is the human's target of 2026-11-11 (`GOAL.md`, `thm_morita_symmetric_monoidal`).

Let `k` be a commutative ring. `Mod_alg(k)` is the double category on `D₀ = AlgCat k` (the `k`-algebras
and `k`-algebra homomorphisms) **induced** (`Cattrace.DoubleCategory.induced`, node
`def_double_category_induced`) from `Mod(ModuleCat k)` (`Cattrace.Bimod.modDoubleCategory` on
`Mon (ModuleCat k)`, node `def_mod_double_category`) along
`G = ModuleCat.MonModuleEquivalenceAlgebra.inverse : AlgCat k ⥤ Mon (ModuleCat k)`,
the inverse of Mathlib's equivalence `ModuleCat.monModuleEquivalenceAlgebra` (node
`mathlib_equivalence_of_categories`): `G A` is the `k`-module `A` with multiplication `LinearMap.mul' k A`
and unit `Algebra.linearMap k A`, and `G f` is `f` as a linear map. Concretely (every clause by `rfl`,
the lemmas of the section `ModAlg`):
* objects the `k`-algebras `A`, vertical morphisms the `k`-algebra homomorphisms (`AlgCat k` itself);
* horizontal 1-cells `A ⇸ B` the bimodule objects `Bimod (G A) (G B)` over `ModuleCat k` (behind the
  synonym `ModHor`, `ModDoubleCategory.lean` "Design"): the `(A, B)`-bimodules on which `k` acts
  centrally, exactly the 1-cells of `Morita k` (node `def_morita_bicategory`);
* squares over `(f : A ⟶ A', g : B ⟶ B')` the equivariant maps `Square (G f) (G g) M N`: `k`-linear
  `α : M.X ⟶ N.X` with `α(a m b) = f(a) α(m) g(b)`; over `(𝟙 A, 𝟙 B)` these are
  `Square (𝟙 (G A)) (𝟙 (G B)) M N` (since `G (𝟙 A) = 𝟙 (G A)` by `rfl`, `inverse_map_id`), i.e.
  Mathlib's bimodule maps `M ⟶ N` through `Square.globularEquiv`;
* `U_A = _A A_A` (`Bimod.regular (G A)`), `U_f = Square.unit (G f)`;
* `M ⊙ N = M ⊗_B N` (Mathlib's `tensorBimod`, the tensor over the middle algebra), on squares
  `Square.hcomp`;
* `a`, `l`, `r` Mathlib's `associatorBimod`, `leftUnitorBimod`, `rightUnitorBimod` as globular squares.
It is Shulman's `Mod` with its objects taken literally as `k`-algebras; `Mod(ModuleCat k)` is the same
double category with its objects taken as monoid objects in `k`-modules.

## Why the re-indexing

`inverse.obj : AlgCat k → Mon (ModuleCat k)` is an equivalence of categories but not a bijection on the
nose: the round trip `inverse.obj (functor.obj M)` has `mul := ofHom (LinearMap.mul' k M)`, equal to
`M.mul` only by `TensorProduct.ext`; and `inverse.obj (A ⊗ B)` is `inverse.obj A ⊗ inverse.obj B`
only up to the monoid isomorphism `inverseμIso` (`Cattrace.Bicategory.Bimod.InverseMonoidal`). So
`AlgCat k` and `Mon (ModuleCat k)` are not equal types, and `Mod(ModuleCat k)` is not a double category
on `AlgCat k`. Re-indexing at the double-category level makes the 0-cells the `k`-algebras literally
while every horizontal datum stays Mathlib's; the mismatch of the two tensor products becomes the
vertical isomorphism `μ`, which Shulman's Theorem 5.1 handles (`lem_mod_alg_double_category_symmetric_monoidal`).
The only non-literal data are the identity square and the constraints `a`, `l`, `r`, which `induced`
moves from the boundary `(𝟙 (G A), 𝟙 (G B))` to `(G (𝟙 A), G (𝟙 B))` by `Sq.transport` (a vertical
composite with an identity square, no cast); for `G = inverse` the two boundaries are equal by `rfl`
(`inverse_map_id`), so the transports are absorbed by `Square.vcomp_id` (`idSq_eq`, `associator_hom_eq`, …).

## Use

`Morita k` is BY DEFINITION `H(Mod_alg(k))`, the horizontal bicategory `Cattrace.DoubleCategory.Horizontal
(AlgCat k)` under the instance of this module (`coord/changes/morita_carrier.md`, ruling (R) of 2026-11-13;
the re-cut `Cattrace.Bicategory.Morita` imports this module, so this module must not import it). The
re-cut reads the structure through the `rfl` lemmas of `ModAlg` below (or `induced`'s API,
`Cattrace.DoubleCategory.induced_hor`, …): nothing about `G.map_id` is needed, it is `rfl` here.
`thm_morita_symmetric_monoidal` then gets the weak symmetric monoidal structure of `Morita k` from
Shulman's Theorem 5.1 (`shulman_symmetric_5_1`) applied to `Mod_alg(k)`, fibrant
(`lem_double_category_induced_fibrant`) and symmetric monoidal (`lem_mod_alg_double_category_symmetric_monoidal`).
**`Mod_alg(k)` is fibrant** (step 3 of `thm_morita_symmetric_monoidal`'s plan; Shulman Example 3.6, lines 630-634,
for rings): the instance `modAlgFibrant := Fibrant.induced inverse` (`Cattrace.DoubleCategory.InducedFibrant`) of G3's
`modDoubleCategoryFibrant : Fibrant (Mon (ModuleCat k))` (`Cattrace.Bicategory.Bimod.ModFibrant`): the chosen
companion of a `k`-algebra homomorphism `f : A ⟶ B` is the chosen companion of `G f` in `Mod(ModuleCat k)`, the
base-change bimodule `f̂ = _A B_B = baseChangeLeft (G f).hom` (`B` with `A` acting through `f` on the left), and its
chosen conjoint is `f̌ = _B B_A = baseChangeRight (G f).hom`; the four squares `ε, η, ε', η'` are G3's (`companionEps`,
… — `𝟙 B` and `f` as linear maps) moved to `Mod_alg(k)`'s boundaries along `rfl` (section "Fibrancy" below).

The instance is a GLOBAL instance on the Mathlib type `AlgCat k`; no other `DoubleCategory` instance on it
exists (checked 2026-11-13), so there is no collision. The hypotheses of `modDoubleCategory` on
`ModuleCat k` — `HasCoequalizers` (Mathlib) and `PreservesColimitsOfSize.{0, 0}` of `tensorLeft X`,
`tensorRight X` — are the instances of `Cattrace.Bicategory.Bimod.ModuleCatColimits`.

## Conventions

Those of `Cattrace.DoubleCategory.Basic` and `ModDoubleCategory.lean`: composition is diagrammatic,
`M ⊙ N : A ⇸ C` for `M : A ⇸ B`, `N : B ⇸ C` (Shulman's `N ⊙ M`), `α ⊙ₘ β` the horizontal composite of
squares, `vcomp α β _ _` "`α` then `β`". The `_def` lemmas are `rfl` lemmas and not `simp` lemmas, as in
`Induced.lean` and `ModDoubleCategory.lean` (the concrete coequalizer form would stop Mathlib's
bicategory lemmas on `H(Mod_alg(k))`): use `rw`/`simp only`, or `exact`/`show`, which unfold the
semireducible `induced` by themselves. Universes: `AlgCat.{u} k : Type (u + 1)`, and `Mod_alg(k)` is
a `DoubleCategory.{u, u + 1} (AlgCat.{u} k)` as `Mod(ModuleCat.{u} k)` is on `Mon (ModuleCat.{u} k)`.
-/

universe u

open CategoryTheory MonoidalCategory Limits
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)

namespace Cattrace.Bimod

variable {k : Type u} [CommRing k]

/-! ### `G = inverse` is strictly functorial

The two facts `coord/changes/morita_carrier.md` §5 flags: `G (𝟙 A) = 𝟙 (G A)` and `G (f ≫ g) = G f ≫ G g`
hold by `rfl` for `inverse` (its `map f` is `f` as a linear map, `AlgHom.toLinearMap`, and the identity and
composite of algebra homomorphisms are the identity and composite of the linear maps on the nose). Checked
first in `lean/.sandbox/G4/def_double_category_induced/InverseMapIdCheck.lean`. `induced` never needs them
definitionally; here they make the transported identity square and constraints of `Mod_alg(k)` compare with
Mathlib's squares without a cast (`idSq_eq`, `associator_hom_eq`, …). -/

/-- `G (𝟙 A) = 𝟙 (G A)` on the nose for `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)`. -/
@[simp]
theorem inverse_map_id (A : AlgCat.{u} k) : inverse.map (𝟙 A) = 𝟙 (inverse.obj A) := rfl

/-- `G (f ≫ g) = G f ≫ G g` on the nose for `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)`. -/
@[simp]
theorem inverse_map_comp {A B C : AlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    inverse.map (f ≫ g) = inverse.map f ≫ inverse.map g := rfl

open Cattrace.DoubleCategory DoubleCategoryStruct

/-- **The double category `Mod_alg(k)`** (Shulman Example 2.4 with the objects taken literally as
`k`-algebras; node `def_mod_alg_double_category`): the double category on `AlgCat k` induced along
`G = inverse : AlgCat k ⥤ Mon (ModuleCat k)` from `Mod(ModuleCat k)` (`modDoubleCategory`). Its 0-cells
are the `k`-algebras, its vertical morphisms the `k`-algebra homomorphisms, its horizontal 1-cells
`A ⇸ B` the bimodules `Bimod (G A) (G B)` over `ModuleCat k` (`ModHor`), its squares over `(f, g)` the
equivariant maps `Square (G f) (G g) M N`, `U_A = Bimod.regular (G A)`, `M ⊙ N = M.tensorBimod N`, and
`a`, `l`, `r` Mathlib's (module docstring; the `rfl` lemmas of `ModAlg`). The only `DoubleCategory`
instance on `AlgCat k`. Not hollow: every datum is `induced`'s, i.e. `Mod(ModuleCat k)`'s, and every
axiom is proved in `Cattrace.DoubleCategory.Induced`. -/
noncomputable instance modAlgDoubleCategory : DoubleCategory (AlgCat.{u} k) :=
  DoubleCategory.induced (inverse (R := k))

/-- `Mod_alg(k)` is `induced inverse` of `Mod(ModuleCat k)`, as a structure. -/
theorem modAlgDoubleCategory_def :
    (modAlgDoubleCategory (k := k)) = DoubleCategory.induced (inverse (R := k)) := rfl

/-! ### The structure of `Mod_alg(k)` read in `Mod(ModuleCat k)` and in Mathlib

`rfl` lemmas (not `simp` lemmas): each datum of `Mod_alg(k)` on `k`-algebras `A, B, …` is the datum of
`Mod(ModuleCat k)` on `G A, G B, …`, i.e. Mathlib's bimodule notion (`Bimod`, `Bimod.regular`,
`tensorBimod`, `Square`, `Square.unit`, `Square.hcomp`), except the identity square and the constraints,
which are the transported ones of `induced` (`_def`, by `rfl`) and equal to Mathlib's squares by
`Square.vcomp_id` (`_eq`). -/

namespace ModAlg

variable {A B C D E F : AlgCat.{u} k}

/-- The horizontal 1-cells `A ⇸ B` of `Mod_alg(k)` are the bimodules `Bimod (G A) (G B)` over `ModuleCat k`
(through the synonym `ModHor`): the `(A, B)`-bimodules with central `k`-action. -/
theorem hor_def (A B : AlgCat.{u} k) : Hor A B = ModHor (inverse.obj A) (inverse.obj B) := rfl

/-- `Hor A B` is Mathlib's `Bimod (G A) (G B)` literally (through `ModHor`). -/
theorem hor_eq_bimod (A B : AlgCat.{u} k) : Hor A B = _root_.Bimod (inverse.obj A) (inverse.obj B) := rfl

/-- The squares of `Mod_alg(k)` over `(f : A ⟶ C, g : B ⟶ D)` are the equivariant maps over `(G f, G g)`:
`k`-linear maps `α : M.X ⟶ N.X` with `α(a m b) = f(a) α(m) g(b)`. -/
theorem sq_def (f : A ⟶ C) (g : B ⟶ D) (M : Hor A B) (N : Hor C D) :
    Sq f g M N = Square (inverse.map f) (inverse.map g) (ModHor.toBimod M) (ModHor.toBimod N) := rfl

/-- The globular squares of `Mod_alg(k)` (the 2-cells of `H(Mod_alg(k)) = Morita k`) are the globular
squares of `Mod(ModuleCat k)`, `Square (𝟙 (G A)) (𝟙 (G B)) M N` — since `G (𝟙 A) = 𝟙 (G A)` by `rfl` — i.e.
Mathlib's bimodule maps `M ⟶ N` through `Square.globularEquiv` (identity on the underlying map). -/
theorem sq_globular_def (M N : Hor A B) :
    Sq (𝟙 A) (𝟙 B) M N =
      Square (𝟙 (inverse.obj A)) (𝟙 (inverse.obj B)) (ModHor.toBimod M) (ModHor.toBimod N) := rfl

/-- The identity square of `Mod_alg(k)` as `induced` builds it: `Mod(ModuleCat k)`'s identity square moved
along `G.map_id` (`Sq.transport`, i.e. followed by an identity square). -/
theorem idSq_def (M : Hor A B) :
    idSq M =
      Sq.transport (D₀ := Mon (ModuleCat.{u} k)) (Square.id (ModHor.toBimod M)) (inverse.map_id A).symm
        (inverse.map_id B).symm := rfl

/-- The identity square of `Mod_alg(k)` is Mathlib's identity square `Square.id M`: the boundaries
`(G (𝟙 A), G (𝟙 B))` and `(𝟙 (G A), 𝟙 (G B))` agree by `rfl`, so the transport of `idSq_def` is one along
`rfl` and is absorbed by `Square.vcomp_id` (equivalently `Sq.transport_rfl`). Not `rfl` itself: the
identity 2-cell of `H(Mod_alg(k)) = Morita k` is Mathlib's up to this one `vcomp_id`, as are the three
constraints (`associator_hom_eq`, `leftUnitor_hom_eq`, `rightUnitor_hom_eq` and their `_inv_eq`). -/
theorem idSq_eq (M : Hor A B) : idSq M = Square.id (ModHor.toBimod M) :=
  Square.vcomp_id _

/-- The vertical composition of `Mod_alg(k)` is `Square.vcomp`, with the boundary witnesses read through
`G` (which is strictly functorial, so they are the given ones up to proof irrelevance). -/
theorem vcomp_def {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F} {f'' : A ⟶ E} {g'' : B ⟶ F}
    {M : Hor A B} {N : Hor C D} {P : Hor E F} (α : Sq f g M N) (β : Sq f' g' N P) (hf : f ≫ f' = f'')
    (hg : g ≫ g' = g'') :
    vcomp α β hf hg =
      Square.vcomp α β ((inverse.map_comp f f').symm.trans (congrArg inverse.map hf))
        ((inverse.map_comp g g').symm.trans (congrArg inverse.map hg)) := rfl

/-- The vertical composition of globular squares (the composition of 2-cells of `H(Mod_alg(k))`) is
`Square.vcomp` over `(𝟙 (G A), 𝟙 (G B))`, i.e. composition of the underlying linear maps. -/
theorem gcomp_def {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P) :
    gcomp α β =
      Square.vcomp α β (Category.comp_id (𝟙 (inverse.obj A))) (Category.comp_id (𝟙 (inverse.obj B))) := rfl

/-- The unit 1-cell `U_A` of `Mod_alg(k)` is the regular bimodule `_A A_A` (`Bimod.regular (G A)`). -/
theorem unit_def (A : AlgCat.{u} k) : unit A = ModHor.of (_root_.Bimod.regular (inverse.obj A)) := rfl

/-- The unit square `U_f` of an algebra homomorphism `f` is `Square.unit (G f)`: `f` as an equivariant map
`U_A → U_B` over `(f, f)`. -/
theorem unitSq_def (f : A ⟶ B) : unitSq f = Square.unit (inverse.map f) := rfl

/-- The horizontal composition `M ⊙ N` of `Mod_alg(k)` is the tensor product over the middle algebra,
Mathlib's `tensorBimod` (the coequalizer `M ⊗_B N`). -/
theorem hcomp_def (M : Hor A B) (N : Hor B C) :
    M ⊙ N = ModHor.of ((ModHor.toBimod M).tensorBimod (ModHor.toBimod N)) := rfl

/-- The horizontal composition of squares of `Mod_alg(k)` is `Square.hcomp` (the map of coequalizers
induced by `α ⊗ β`, `Cattrace.Bimod.squareTensor`). -/
theorem hcompSq_def {f : A ⟶ D} {g : B ⟶ E} {h : C ⟶ F} {M : Hor A B} {N : Hor B C} {M' : Hor D E}
    {N' : Hor E F} (α : Sq f g M M') (β : Sq g h N N') :
    α ⊙ₘ β = Square.hcomp α β := rfl

/-- Left whiskering in `H(Mod_alg(k))`, `1_M ⊙ₘ η`, is Mathlib's `Bimod.whiskerLeft` as a globular square
(G1's `Square.hcomp_id_ofHom`, after `idSq_eq`). -/
theorem idSq_hcompSq_eq (M : Hor A B) {N N' : Hor B C} (η : Sq (𝟙 B) (𝟙 C) N N') :
    idSq M ⊙ₘ η =
      Square.ofHom (_root_.Bimod.whiskerLeft (ModHor.toBimod M) (Square.toHom η)) := by
  rw [hcompSq_def, idSq_eq]
  exact Square.hcomp_id_ofHom (ModHor.toBimod M) (Square.toHom η)

/-- Right whiskering in `H(Mod_alg(k))`, `η ⊙ₘ 1_N`, is Mathlib's `Bimod.whiskerRight` as a globular square
(G1's `Square.hcomp_ofHom_id`, after `idSq_eq`). -/
theorem hcompSq_idSq_eq {M M' : Hor A B} (η : Sq (𝟙 A) (𝟙 B) M M') (N : Hor B C) :
    η ⊙ₘ idSq N =
      Square.ofHom (_root_.Bimod.whiskerRight (Square.toHom η) (ModHor.toBimod N)) := by
  rw [hcompSq_def, idSq_eq]
  exact Square.hcomp_ofHom_id (Square.toHom η) (ModHor.toBimod N)

/-- The associator of `Mod_alg(k)` as `induced` builds it: `Mod(ModuleCat k)`'s, transported along
`G.map_id` (`GlobularIso.induced`). -/
theorem associator_def (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    DoubleCategory.associator M N P =
      GlobularIso.induced (inverse (R := k))
        (DoubleCategory.associator (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)) := rfl

/-- The left unitor of `Mod_alg(k)` as `induced` builds it. -/
theorem leftUnitor_def (M : Hor A B) :
    DoubleCategory.leftUnitor M =
      GlobularIso.induced (inverse (R := k)) (DoubleCategory.leftUnitor (ModHor.toBimod M)) := rfl

/-- The right unitor of `Mod_alg(k)` as `induced` builds it. -/
theorem rightUnitor_def (M : Hor A B) :
    DoubleCategory.rightUnitor M =
      GlobularIso.induced (inverse (R := k)) (DoubleCategory.rightUnitor (ModHor.toBimod M)) := rfl

/-- The associator of `Mod_alg(k)` is Mathlib's `associatorBimod` as a globular square (forward). -/
theorem associator_hom_eq (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    (DoubleCategory.associator M N P).hom =
      Square.ofHom
        (_root_.Bimod.associatorBimod (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)).hom :=
  Square.vcomp_id _

/-- The associator of `Mod_alg(k)` is Mathlib's `associatorBimod` as a globular square (inverse). -/
theorem associator_inv_eq (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    (DoubleCategory.associator M N P).inv =
      Square.ofHom
        (_root_.Bimod.associatorBimod (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)).inv :=
  Square.vcomp_id _

/-- The left unitor of `Mod_alg(k)` is Mathlib's `leftUnitorBimod` as a globular square (forward). -/
theorem leftUnitor_hom_eq (M : Hor A B) :
    (DoubleCategory.leftUnitor M).hom =
      Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).hom :=
  Square.vcomp_id _

/-- The left unitor of `Mod_alg(k)` is Mathlib's `leftUnitorBimod` as a globular square (inverse). -/
theorem leftUnitor_inv_eq (M : Hor A B) :
    (DoubleCategory.leftUnitor M).inv =
      Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).inv :=
  Square.vcomp_id _

/-- The right unitor of `Mod_alg(k)` is Mathlib's `rightUnitorBimod` as a globular square (forward). -/
theorem rightUnitor_hom_eq (M : Hor A B) :
    (DoubleCategory.rightUnitor M).hom =
      Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).hom :=
  Square.vcomp_id _

/-- The right unitor of `Mod_alg(k)` is Mathlib's `rightUnitorBimod` as a globular square (inverse). -/
theorem rightUnitor_inv_eq (M : Hor A B) :
    (DoubleCategory.rightUnitor M).inv =
      Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).inv :=
  Square.vcomp_id _

end ModAlg

/-! ### Fibrancy: `Mod_alg(k)` has companions and conjoints

Shulman, Definition 3.4 and Example 3.6 (lines 618-634); step 3 of `thm_morita_symmetric_monoidal`'s plan. The
instance is `Fibrant.induced inverse` (`lem_double_category_induced_fibrant`, `Cattrace.DoubleCategory.InducedFibrant`)
of G3's `modDoubleCategoryFibrant` (`lem_mod_double_category_fibrant`, `Cattrace.Bicategory.Bimod.ModFibrant`). The
lemmas read it back: the chosen companion of `f : A ⟶ B` is the induced form of `modCompanion (G f)`, so
`f̂ = baseChangeLeft (G f).hom` and `f̌ = baseChangeRight (G f).hom` by `rfl` (`hat_def`, `check_def`), and the four
squares are G3's `companionEps (G f)`, `companionEta (G f)`, `conjointEps (G f)`, `conjointEta (G f)` moved along
`G.map_id` (`_def`, by `rfl`), hence equal to them by one `Square.vcomp_id` (`_eq`, the boundaries agreeing by `rfl`),
with underlying linear maps `𝟙 B` and `f` (`_hom`). -/

/-- **`Mod_alg(k)` is fibrant** (Shulman Definition 3.4, Example 3.6; node `def_mod_alg_double_category`, used by
`thm_morita_symmetric_monoidal` through `shulman_symmetric_5_1`): the chosen companion of a `k`-algebra homomorphism
`f : A ⟶ B` is the induced one (`Companion.induced`) of the chosen companion `_A B_B` of `G f` in `Mod(ModuleCat k)`,
its chosen conjoint the induced one of `_B B_A` (`modDoubleCategoryFibrant`). -/
noncomputable instance modAlgFibrant : Fibrant (AlgCat.{u} k) :=
  Fibrant.induced (inverse (R := k))

/-- `Mod_alg(k)`'s fibrancy is `Fibrant.induced inverse` of `Mod(ModuleCat k)`'s, as a structure. -/
theorem modAlgFibrant_def : (modAlgFibrant (k := k)) = Fibrant.induced (inverse (R := k)) := rfl

namespace ModAlg

variable {A B : AlgCat.{u} k} (f : A ⟶ B)

/-- The chosen companion of `f` in `Mod_alg(k)` is the induced form of G3's `modCompanion (G f)`. -/
theorem companion_def :
    Fibrant.companion f = Companion.induced (inverse (R := k)) (modCompanion (inverse.map f)) := rfl

/-- The chosen conjoint of `f` in `Mod_alg(k)` is the induced form of G3's `modConjoint (G f)`. -/
theorem conjoint_def :
    Fibrant.conjoint f = Conjoint.induced (inverse (R := k)) (modConjoint (inverse.map f)) := rfl

/-- `f̂ = _A B_B`: the companion 1-cell of `f : A ⟶ B` is `B` as an `(A, B)`-bimodule through `f` on the left
(`baseChangeLeft`). -/
theorem hat_def : Fibrant.hat f = ModHor.of (baseChangeLeft (inverse.map f).hom) := rfl

/-- `f̌ = _B B_A`: the conjoint 1-cell of `f : A ⟶ B` is `B` as a `(B, A)`-bimodule through `f` on the right
(`baseChangeRight`). -/
theorem check_def : Fibrant.check f = ModHor.of (baseChangeRight (inverse.map f).hom) := rfl

/-- `ε_f` as `Fibrant.induced` builds it: G3's `companionEps (G f)` moved along `G.map_id`. -/
theorem hatEps_def :
    Fibrant.hatEps f =
      Sq.transport (D₀ := Mon (ModuleCat.{u} k)) (companionEps (inverse.map f)) rfl (inverse.map_id B).symm := rfl

/-- `ε_f : f̂ → U_B` over `(f, 𝟙 B)` is G3's `companionEps (G f)` (the transport is along `rfl`). -/
theorem hatEps_eq : Fibrant.hatEps f = companionEps (inverse.map f) := Square.vcomp_id _

/-- `η_f` as `Fibrant.induced` builds it: G3's `companionEta (G f)` moved along `G.map_id`. -/
theorem hatEta_def :
    Fibrant.hatEta f =
      Sq.transport (D₀ := Mon (ModuleCat.{u} k)) (companionEta (inverse.map f)) (inverse.map_id A).symm rfl := rfl

/-- `η_f : U_A → f̂` over `(𝟙 A, f)` is G3's `companionEta (G f)`. -/
theorem hatEta_eq : Fibrant.hatEta f = companionEta (inverse.map f) := Square.vcomp_id _

/-- `ε'_f` as `Fibrant.induced` builds it: G3's `conjointEps (G f)` moved along `G.map_id`. -/
theorem checkEps_def :
    Fibrant.checkEps f =
      Sq.transport (D₀ := Mon (ModuleCat.{u} k)) (conjointEps (inverse.map f)) (inverse.map_id B).symm rfl := rfl

/-- `ε'_f : f̌ → U_B` over `(𝟙 B, f)` is G3's `conjointEps (G f)`. -/
theorem checkEps_eq : Fibrant.checkEps f = conjointEps (inverse.map f) := Square.vcomp_id _

/-- `η'_f` as `Fibrant.induced` builds it: G3's `conjointEta (G f)` moved along `G.map_id`. -/
theorem checkEta_def :
    Fibrant.checkEta f =
      Sq.transport (D₀ := Mon (ModuleCat.{u} k)) (conjointEta (inverse.map f)) rfl (inverse.map_id A).symm := rfl

/-- `η'_f : U_A → f̌` over `(f, 𝟙 A)` is G3's `conjointEta (G f)`. -/
theorem checkEta_eq : Fibrant.checkEta f = conjointEta (inverse.map f) := Square.vcomp_id _

/-- The underlying linear map of `ε_f` is the identity of `B`. -/
theorem hatEps_hom : (Fibrant.hatEps f).hom = 𝟙 (inverse.obj B).X := by
  rw [hatEps_eq]; rfl

/-- The underlying linear map of `η_f` is `f`. -/
theorem hatEta_hom : (Fibrant.hatEta f).hom = (inverse.map f).hom := by
  rw [hatEta_eq]; rfl

/-- The underlying linear map of `ε'_f` is the identity of `B`. -/
theorem checkEps_hom : (Fibrant.checkEps f).hom = 𝟙 (inverse.obj B).X := by
  rw [checkEps_eq]; rfl

/-- The underlying linear map of `η'_f` is `f`. -/
theorem checkEta_hom : (Fibrant.checkEta f).hom = (inverse.map f).hom := by
  rw [checkEta_eq]; rfl

end ModAlg

end Cattrace.Bimod
