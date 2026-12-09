import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Cattrace.DoubleCategory.Horizontal
import Cattrace.Bicategory.Bimod.ModDoubleCategory
import Cattrace.Bicategory.Bimod.ModAlgDoubleCategory
/-!
# The Morita bicategory of a commutative ring

The (non-derived) Morita bicategory `Morita k` of a commutative ring `k` (Campbell–Ponto,
`literature/iterated_traces-src/iterated_traces.tex` line 278, Notation lines 280-282, line 983;
`GOAL.md`, row "Definitions 6.3 and 6.10, for the Morita bicategory"; Johnson–Yau Example
`ex:bimodules`, `2cat_bicat.tex` lines 341-358; Shulman Example 2.4, `smbicat.tex` line 251):
0-cells
the `k`-algebras, 1-cells the `(A, B)`-bimodules on which `k` acts centrally, 2-cells the bimodule
homomorphisms, `M ⊙ N = M ≫ N` the tensor product over the middle algebra, `U_A = 𝟙 A = _A A_A`.

## The carrier (changed 2026-11-13, `coord/changes/morita_carrier.md`)

`Morita k` is the horizontal bicategory `H(Mod_alg(k))` (`Cattrace.DoubleCategory.Horizontal`, node
`def_horizontal_bicategory`) of the double category `Mod_alg(k)` of `k`-algebras, `k`-algebra
homomorphisms, bimodules with central `k`-action and equivariant maps
(`Cattrace.Bimod.modAlgDoubleCategory`,
node `def_mod_alg_double_category`): Shulman's double category `Mod` (Example 2.4, rings being
`k = ℤ`)
over `C = ModuleCat k` (`Cattrace.Bimod.modDoubleCategory`, node `def_mod_double_category`),
re-indexed
along `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)`, the inverse of Mathlib's equivalence
`ModuleCat.monModuleEquivalenceAlgebra`, so that its objects are literally the `k`-algebras
(`Cattrace.DoubleCategory.induced`, node `def_double_category_induced`). Clause by clause: a 0-cell
is
`⟨A⟩` for a `k`-algebra `A` (`Horizontal.mk`, bijective on the nose); a 1-cell `A ⟶ B` is Mathlib's
bimodule object `Bimod (G A) (G B)` over `ModuleCat k` (behind the synonym `ModHor`), i.e. a
`k`-module
with `k`-linear, hence `k`-central, `A`- and `B`-actions; a 2-cell `M ⟶ N` is a globular square
`Sq (𝟙 A) (𝟙 B) M N = Square (𝟙 (G A)) (𝟙 (G B)) M N` (`inverse.map (𝟙 A) = 𝟙 _` by `rfl`), a
`k`-linear
map `α : M.X ⟶ N.X` with `actLeft ≫ α = (𝟙 ⊗ₘ α) ≫ actLeft` and
`actRight ≫ α = (α ⊗ₘ 𝟙) ≫ actRight` — a
bimodule homomorphism, the same data as Mathlib's `Bimod.Hom` (`Square.globularEquiv`, identity on
the
map); `M ≫ N = M.tensorBimod N` (the coequalizer `M ⊗_B N`), `𝟙 A = Bimod.regular (G A)`;
whiskerings,
`α_`, `λ_`, `ρ_` Mathlib's `Bimod.whiskerLeft/Right`, `associatorBimod`, `leftUnitorBimod`,
`rightUnitorBimod` read as globular squares (`Square.ofHom`) — up to `Sq.transport_rfl` (one
`vcomp_id`),
since `DoubleCategory.induced` moves `D`'s identity squares and constraints along `inverse.map_id`
(itself `rfl`); everything else by `rfl`. Rings are the case `k = ℤ`
(`AlgCat.intEquivalence : AlgCat ℤ ≌ RingCat`).

Why this carrier and not Mathlib's `Bimod.monBicategory` induced along `G` (the first version of
this
module, 2026-11-12): the target `thm_morita_symmetric_monoidal` obtains the weak symmetric monoidal
structure of `Morita k` from Shulman's Theorem 5.1 on the fibrant symmetric monoidal double category
`Mod_alg(k)`, whose conclusion is about `H(Mod_alg(k))`; the induced bicategory on `BimodBicat`
relates to
it only by an isomorphism of bicategories (2-cells `Square` vs `Bimod.Hom`; `G` not a bijection on
the
nose), whose transport would have been a sourceless theorem (6.5-9.5 hand-days) or casts. With
`Morita k
:= H(Mod_alg(k))` the structure is on the nose. `Morita
k` is not a strict 2-category (`⊙` is a coequalizer),
so only the fully weak classes (`def_symmetric_monoidal_bicategory_weak`) apply to it.

`BimodBicat C`, the type synonym of `Mon C` carrying Mathlib's `Bimod.monBicategory` as its
`Bicategory`
instance (kept apart from `Mon C`, whose category is that of monoid homomorphisms), stays here with
its
`rfl` bridges `BimodBicat.*_def` (the `lean_local` form of the leaf `mathlib_bimod_bicategory`);
the two
`PreservesColimitsOfSize.{0, 0}` instances on `ModuleCat k` moved to
`Cattrace.Bicategory.Bimod.ModuleCatColimits`.

Conventions: `B(A, B)` is `A ⟶ B`, `M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, `a`, `l`, `r` are `α_`,
`λ_`, `ρ_`
(node `mathlib_bicategory`); the lemmas below are `rfl` and not `simp` lemmas (the concrete
coequalizer
form would stop Mathlib's bicategory lemmas from applying).
-/

universe u u₁ v₁

open CategoryTheory Limits

namespace Cattrace

noncomputable section

section BimodBicat

open Bicategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- The monoid objects of a monoidal category `C`, as the 0-cells of Mathlib's bicategory
`Bimod.monBicategory` of monoid objects, bimodule objects and bimodule maps (DAG leaf
`mathlib_bimod_bicategory`): a type synonym for `Mon C` whose `Bicategory` instance is
`Bimod.monBicategory`, kept apart from `Mon C` itself, whose category is that of monoid
homomorphisms (see the implementation notes). For `C = ModuleCat k` this is the Morita bicategory
with the 0-cells written as monoid objects; `Morita k` makes them `k`-algebras. -/
def BimodBicat := Mon C

variable {C}

/-- A monoid object as a 0-cell of `BimodBicat C` (the identity). -/
abbrev BimodBicat.of (X : Mon C) : BimodBicat C := X

/-- The monoid object of a 0-cell of `BimodBicat C` (the identity). -/
abbrev BimodBicat.toMon (X : BimodBicat C) : Mon C := X

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- Mathlib's bicategory of monoid objects and bimodule objects, `Bimod.monBicategory`, as the
bicategory structure of `BimodBicat C`: `Hom X Y = Bimod X Y`, `𝟙 X = Bimod.regular X`,
`≫ = Bimod.tensorBimod`, whiskerings `Bimod.whiskerLeft`, `Bimod.whiskerRight`, `α_`, `λ_`, `ρ_`
the isomorphisms `Bimod.associatorBimod`, `Bimod.leftUnitorBimod`, `Bimod.rightUnitorBimod`
(`BimodBicat.id_def`, `BimodBicat.comp_def`, ... below, all by `rfl`). -/
instance BimodBicat.instBicategory : Bicategory (BimodBicat C) :=
  Bimod.monBicategory (C := C)

namespace BimodBicat

/- The bridges from the bicategory structure of `BimodBicat C` to Mathlib's `Bimod` notions. They
are not `simp` lemmas: rewriting `≫`, `◁`, `α_`, ... into coequalizers would stop Mathlib's
bicategory lemmas from applying; use them with `rw` or `simp only` where the concrete form is
wanted. -/

/-- The 1-cells `X ⟶ Y` of `BimodBicat C` are the bimodule objects `Bimod X Y`. -/
theorem hom_def (X Y : BimodBicat C) : (X ⟶ Y) = Bimod (toMon X) (toMon Y) := rfl

/-- The unit 1-cell of `BimodBicat C` is the regular bimodule, `X` acting on itself by `μ`. -/
theorem id_def (X : BimodBicat C) : 𝟙 X = Bimod.regular (toMon X) := rfl

/-- Composition of 1-cells in `BimodBicat C` is the tensor product over the middle monoid object,
the coequalizer `Bimod.tensorBimod`. -/
theorem comp_def {X Y Z : BimodBicat C} (M : X ⟶ Y) (N : Y ⟶ Z) :
    M ≫ N = Bimod.tensorBimod M N := rfl

/-- Left whiskering in `BimodBicat C` is `Bimod.whiskerLeft`. -/
theorem whiskerLeft_def {X Y Z : BimodBicat C} (M : X ⟶ Y) {N₁ N₂ : Y ⟶ Z} (η : N₁ ⟶ N₂) :
    M ◁ η = Bimod.whiskerLeft M η := rfl

/-- Right whiskering in `BimodBicat C` is `Bimod.whiskerRight`. -/
theorem whiskerRight_def {X Y Z : BimodBicat C} {M₁ M₂ : X ⟶ Y} (η : M₁ ⟶ M₂) (N : Y ⟶ Z) :
    η ▷ N = Bimod.whiskerRight η N := rfl

/-- The associator of `BimodBicat C` is `Bimod.associatorBimod`. -/
theorem associator_def {W X Y Z : BimodBicat C} (M : W ⟶ X) (N : X ⟶ Y) (P : Y ⟶ Z) :
    α_ M N P = Bimod.associatorBimod M N P := rfl

/-- The left unitor of `BimodBicat C` is `Bimod.leftUnitorBimod`. -/
theorem leftUnitor_def {X Y : BimodBicat C} (M : X ⟶ Y) : λ_ M = Bimod.leftUnitorBimod M := rfl

/-- The right unitor of `BimodBicat C` is `Bimod.rightUnitorBimod`. -/
theorem rightUnitor_def {X Y : BimodBicat C} (M : X ⟶ Y) : ρ_ M = Bimod.rightUnitorBimod M := rfl

end BimodBicat

end BimodBicat

section Definition
variable (k : Type u) [CommRing k]
/-- The (non-derived) Morita bicategory of the commutative ring `k` (Campbell–Ponto,
`iterated_traces.tex` lines 278-282 and 983; `GOAL.md`, row "Definitions 6.3 and 6.10, for the
Morita
bicategory"; Johnson–Yau Example `ex:bimodules`; Shulman Example 2.4): the horizontal bicategory
`H(Mod_alg(k))` of the double category `Mod_alg(k)` of `k`-algebras and bimodules
(`Cattrace.Bimod.modAlgDoubleCategory`, Shulman's `Mod` over `ModuleCat k` re-indexed along
`inverse : AlgCat k ⥤ Mon (ModuleCat k)`). 0-cells `⟨A⟩` for the `k`-algebras `A`, 1-cells `A ⟶ B`
the
`(A, B)`-bimodules with central `k`-action (Mathlib's `Bimod` over `ModuleCat k`), 2-cells the
bimodule
homomorphisms as globular squares, `M ≫ N = M ⊗_B N`, `𝟙 A = _A A_A`; its `Bicategory` instance is
`Horizontal.bicategory`. Rings are the case `k = ℤ`. -/
abbrev Morita : Type (u + 1) := DoubleCategory.Horizontal (AlgCat.{u} k)
example : Bicategory (Morita k) := inferInstance
end Definition

namespace Morita

open DoubleCategory DoubleCategoryStruct Bicategory Cattrace.Bimod

variable {k : Type u} [CommRing k]

/-- A `k`-algebra as a 0-cell of `Morita k`. -/
abbrev ofAlg (A : AlgCat.{u} k) : Morita k := ⟨A⟩
/-- The `k`-algebra underlying a 0-cell of `Morita k`. -/
abbrev toAlg (A : Morita k) : AlgCat.{u} k := A.as
@[simp] theorem toAlg_ofAlg (A : AlgCat.{u} k) : toAlg (ofAlg A) = A := rfl
@[simp] theorem ofAlg_toAlg (A : Morita k) : ofAlg (toAlg A) = A := rfl
/-- The elements of a 0-cell of `Morita k` are those of the algebra. -/
instance instCoeSort : CoeSort (Morita k) (Type u) := ⟨fun A => (toAlg A : Type u)⟩
/-- A 0-cell of `Morita k` is a ring. -/
instance instRing (A : Morita k) : Ring A := inferInstanceAs (Ring (toAlg A))
/-- A 0-cell of `Morita k` is a `k`-algebra. -/
instance instAlgebra (A : Morita k) : Algebra k A := inferInstanceAs (Algebra k (toAlg A))
/-- The monoid object of `ModuleCat k` of a 0-cell `A`: the `k`-module `A` with
`μ = LinearMap.mul' k A`
and `η = Algebra.linearMap k A` (`ModuleCat.MonModuleEquivalenceAlgebra.inverse`); the 1-cells out
of
and into `A` are the bimodule objects over `toMon A`. -/
abbrev toMon (A : Morita k) : Mon (ModuleCat.{u} k) :=
  (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := k)).obj A.as

/-- The 1-cells `A ⟶ B` of `Morita k` are the bimodule objects `Bimod (toMon A) (toMon B)` (behind
the synonym `ModHor`): the `(A, B)`-bimodules with central `k`-action. -/
theorem hom_def (A B : Morita k) : (A ⟶ B) = _root_.Bimod (toMon A) (toMon B) := rfl
/-- The 1-cells as bimodule objects, as an equivalence of types (both maps the identity). -/
def homEquivBimod (A B : Morita k) : (A ⟶ B) ≃ _root_.Bimod (toMon A) (toMon B) where
  toFun M := ModHor.toBimod M
  invFun M := ModHor.of M
  left_inv _ := rfl
  right_inv _ := rfl
/-- The unit 1-cell `U_A = 𝟙 A` is `_A A_A`, the regular bimodule (the paper's Notation, line 281).
-/
theorem id_toBimod (A : Morita k) : ModHor.toBimod (𝟙 A) = _root_.Bimod.regular (toMon A) := rfl
/-- `M ⊙ N = M ≫ N` is the tensor product over the middle algebra, Mathlib's `tensorBimod`, the
coequalizer `M ⊗_B N` (the paper's Notation, line 281; Johnson–Yau, `c(N, M) = M ⊗_S N`). -/
theorem comp_toBimod {A B C : Morita k} (M : A ⟶ B) (N : B ⟶ C) :
    ModHor.toBimod (M ≫ N) = (ModHor.toBimod M).tensorBimod (ModHor.toBimod N) := rfl
/-- The 2-cells `M ⟶ N` of `Morita k` are the globular squares over `(𝟙 A, 𝟙 B)`: `k`-linear maps
`α : M.X ⟶ N.X` with `actLeft ≫ α = (𝟙 ⊗ₘ α) ≫ actLeft`, `actRight ≫ α = (α ⊗ₘ 𝟙) ≫ actRight` — the
bimodule homomorphisms (`inverse.map (𝟙 A) = 𝟙 _` by `rfl`). -/
theorem hom₂_def {A B : Morita k} (M N : A ⟶ B) :
    (M ⟶ N) = Square (𝟙 (toMon A)) (𝟙 (toMon B)) (ModHor.toBimod M) (ModHor.toBimod N) := rfl
/-- The 2-cells are Mathlib's bimodule maps `Bimod.Hom` (`Square.globularEquiv`, identity on the
underlying map in both directions). -/
def hom₂EquivBimodHom {A B : Morita k} (M N : A ⟶ B) :
    (M ⟶ N) ≃ (ModHor.toBimod M ⟶ ModHor.toBimod N) :=
  Square.globularEquiv


/-- The identity 2-cell is the identity bimodule map (`ModAlg.idSq_eq`). -/
theorem id₂_toHom {A B : Morita k} (M : A ⟶ B) : Square.toHom (𝟙 M) = 𝟙 (ModHor.toBimod M) :=
  congrArg Square.toHom (ModAlg.idSq_eq M)

/-- Left whiskering in `Morita k` is Mathlib's `Bimod.whiskerLeft`, `M ⊗_B (−)` on bimodule maps
(`Square.hcomp_id_ofHom`). -/
theorem whiskerLeft_def {A B C : Morita k} (M : A ⟶ B) {N N' : B ⟶ C} (η : N ⟶ N') :
    M ◁ η = Square.ofHom (_root_.Bimod.whiskerLeft (ModHor.toBimod M) (Square.toHom η)) :=
  ModAlg.idSq_hcompSq_eq M η

/-- Right whiskering in `Morita k` is Mathlib's `Bimod.whiskerRight`, `(−) ⊗_B N` on bimodule maps
(`Square.hcomp_ofHom_id`). -/
theorem whiskerRight_def {A B C : Morita k} {M M' : A ⟶ B} (η : M ⟶ M') (N : B ⟶ C) :
    η ▷ N = Square.ofHom (_root_.Bimod.whiskerRight (Square.toHom η) (ModHor.toBimod N)) :=
  ModAlg.hcompSq_idSq_eq η N

/-- The associator `a : (M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)` is the canonical isomorphism
`(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)` (Johnson–Yau `ex:bimodules`): Mathlib's `associatorBimod`. -/
theorem associator_hom_def {A B C D : Morita k} (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) :
    (α_ M N P).hom = Square.ofHom (_root_.Bimod.associatorBimod (ModHor.toBimod M)
      (ModHor.toBimod N) (ModHor.toBimod P)).hom :=
  ModAlg.associator_hom_eq M N P
/-- The inverse of the associator is that of `associatorBimod`. -/
theorem associator_inv_def {A B C D : Morita k} (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) :
    (α_ M N P).inv = Square.ofHom (_root_.Bimod.associatorBimod (ModHor.toBimod M)
      (ModHor.toBimod N) (ModHor.toBimod P)).inv :=
  ModAlg.associator_inv_eq M N P
/-- The left unitor `l : U_A ⊙ M ≅ M` is the canonical `A ⊗_A M ≅ M`: Mathlib's `leftUnitorBimod`.
-/
theorem leftUnitor_hom_def {A B : Morita k} (M : A ⟶ B) :
    (λ_ M).hom = Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).hom :=
  ModAlg.leftUnitor_hom_eq M
/-- The inverse of the left unitor is that of `leftUnitorBimod`. -/
theorem leftUnitor_inv_def {A B : Morita k} (M : A ⟶ B) :
    (λ_ M).inv = Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).inv :=
  ModAlg.leftUnitor_inv_eq M
/-- The right unitor `r : M ⊙ U_B ≅ M` is the canonical `M ⊗_B B ≅ M`: Mathlib's
`rightUnitorBimod`. -/
theorem rightUnitor_hom_def {A B : Morita k} (M : A ⟶ B) :
    (ρ_ M).hom = Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).hom :=
  ModAlg.rightUnitor_hom_eq M
/-- The inverse of the right unitor is that of `rightUnitorBimod`. -/
theorem rightUnitor_inv_def {A B : Morita k} (M : A ⟶ B) :
    (ρ_ M).inv = Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).inv :=
  ModAlg.rightUnitor_inv_eq M

end Morita
end
end Cattrace
