import Mathlib.CategoryTheory.Category.Basic

/-!
# (Pseudo) double categories

DAG node `def_double_category`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.1
(lines 140-167) with its unpacking (lines 175-226: terminology, the square (2.2), the two
compositions and their interchange law, the unit squares `U_f`, strict vertical and weak horizontal
composition) and the globular 2-morphisms (lines 243-246). The paper (Campbell–Ponto,
`literature/iterated_traces-src/iterated_traces.tex`) "freely uses the language of double
categories" (line 2238), and its Definition `defn:double_cat` (line 2268) is one.

## The indexed presentation

Shulman's definition is a category `D₀` of objects and vertical 1-morphisms, a category `D₁` of
horizontal 1-cells and 2-morphisms, functors `S, T : D₁ → D₀`, `U : D₀ → D₁`,
`⊙ : D₁ ×_{D₀} D₁ → D₁` with `S(U_A) = T(U_A) = A`, `S(M ⊙ N) = S N`, `T(M ⊙ N) = T M` (his order),
natural isomorphisms `a`, `l`, `r` in `D₁` whose images under `S` and `T` are identities, and the
pentagon and triangle. The node states the equivalent *indexed* presentation, which this module
formalizes: the horizontal 1-cells are indexed by their source and target, `Hor A B`, and the
2-morphisms by their whole boundary, `Sq f g M N` (top `M : A ⇸ B`, bottom `N : C ⇸ D`, left
`f : A ⟶ C`, right `g : B ⟶ D`, Shulman's square (2.2)). Then the pullback `D₁ ×_{D₀} D₁` and the
four equations on `S` and `T` are definitional, and "`S(a)` is an identity" is the type of `a`.
The category `D₁` of Shulman's definition, with `S`, `T`, `U`, `⊙` as functors, is recovered from this
presentation in the module `Cattrace.DoubleCategory.Arrows` (the second module of this node): the
equivalence of the two presentations that the node states.

## Conventions

* Composition is diagrammatic throughout the project: `f ≫ g` is "`f` then `g`" (Shulman's
  `g ∘ f`), and `M ⊙ N : A ⇸ C` for `M : A ⇸ B`, `N : B ⇸ C` (Shulman writes `N ⊙ M` for this
  1-cell, lines 199-204; so his `S(M ⊙ N) = S N`, `T(M ⊙ N) = T M` read `S(M ⊙ N) = S M`,
  `T(M ⊙ N) = T N` here). `α ⊙ₘ β` is the horizontal composition of squares (Shulman's `β ⊙ α`),
  `vcomp α β _ _` the vertical one (his `β ∘ α`).
* **Boundaries of vertical composites.** The vertical composite of `α : Sq f g M N` and
  `β : Sq f' g' N P` lives over `(f ≫ f', g ≫ g')`, and `f ≫ 𝟙 = f`, `(f ≫ f') ≫ f'' = f ≫ (f' ≫ f'')`
  hold only propositionally in `D₀`. So that no axiom needs a transport of squares along an equality
  of boundaries, `vcomp` takes the boundary of the composite as an argument together with the
  proofs that it is the composite: `vcomp α β (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') : Sq f'' g'' M P`.
  Every axiom is then an equation in one type `Sq f g M P`, with the witnesses `Category.comp_id`,
  `Category.id_comp` or `rfl`; by proof irrelevance the witnesses never matter, and the composite
  with the literal boundary is `vcomp α β rfl rfl`. The node's paragraph "BOUNDARY TRANSPORT"
  (the transport `Sq.cast p q : Sq f g M N → Sq f' g' M N` along equalities `p : f = f'`, `q : g = g'`
  of the boundary, with its laws) is realized in `Cattrace.DoubleCategory.Arrows` as a *derived*
  operation, `Eq.rec` along `p` and `q`, whose laws (identity, composition, injectivity,
  commutation with the two compositions and with `U`) are proved by `subst`; the node offers the
  two readings of an equation between squares with boundaries equal only by a law of `D₀`, "with
  the cast written, or equivalently with the boundary composite spelled out and compared through
  the law", and this module takes the second as primitive, the first being
  `vcomp α β h k = Sq.cast h k (vcomp α β rfl rfl)`. This is the only point where the module
  departs from the literal shape of the node's text, which it reproduces otherwise.
* The globular isomorphisms `a`, `l`, `r` are `GlobularIso`s: a square over `(𝟙 A, 𝟙 B)` with an
  inverse and the two inverse equations, the shape of Mathlib's `Iso` in the category of globular
  squares (the hom-category of the horizontal bicategory, which is G4's node
  `def_horizontal_bicategory` and not defined here), so that `H(D)` can take them as its
  associator and unitors by reading off the four fields.
* Two layers, as Mathlib's `CategoryStruct`/`Category` and the library's `MonoidalBicategoryStruct`/
  `MonoidalBicategory`: `DoubleCategoryStruct` holds the data, `DoubleCategory` the data of `a`, `l`,
  `r` and the axioms. Both are classes on the type `D₀` of objects over its `Category` instance,
  as `Bicategory B` is a class on `B`: a type carries one double category, and the instances
  `Mod(C)` on `Mon C` (G4's `def_mod_double_category`) and `D × E` on the product type
  (`def_double_category_prod`) are instances on their types of objects.
* Universes: objects `Type u`, vertical 1-morphisms `Type v`, horizontal 1-cells `Type v'`,
  squares `Type w`; `H(D)` is then a `Bicategory.{w, v'}`.

The other notions of Shulman's Section 2 and 3 (the horizontal bicategory `H(D)`, double functors
and transformations, companions and fibrancy, monoidal double categories) are nodes of their own
(`def_horizontal_bicategory`, `def_double_functor`, `def_double_transformation`, `def_companion`,
`def_fibrant_double_category`, `def_monoidal_double_category`) and are not in this module.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace

/-- The data of a (pseudo) double category on the category `D₀` of objects and vertical
1-morphisms (Shulman, Definition 2.1, lines 140-156, in the indexed presentation of the node):
the horizontal 1-cells `Hor A B` (the objects of `D₁` with source `A` and target `B`), the squares
`Sq f g M N` (the 2-morphisms `M → N` of `D₁` with `S α = f`, `T α = g`, diagram (2.2), lines
182-190), the identity squares and the vertical composition (the category structure of `D₁`,
lines 199-203), the horizontal units `U_A` and unit squares `U_f` (the functor `U`, lines 144,
215-218) and the horizontal composition of 1-cells and of squares (the functor `⊙`, lines 146,
204-210). The axioms are in `Cattrace.DoubleCategory`. -/
class DoubleCategoryStruct (D₀ : Type u) [Category.{v} D₀] where
  /-- The horizontal 1-cells `M : A ⇸ B` (Shulman line 177: the objects `M` of `D₁` with
  `S(M) = A`, `T(M) = B`). -/
  Hor : D₀ → D₀ → Type v'
  /-- The squares: `Sq f g M N` is the type of 2-morphisms `α : M → N` of `D₁` with `S(α) = f` and
  `T(α) = g`, drawn with top `M : A ⇸ B`, bottom `N : C ⇸ D`, left `f : A ⟶ C` and right
  `g : B ⟶ D` (Shulman's diagram (2.2), lines 182-190). -/
  Sq : ∀ {A B C D : D₀}, (A ⟶ C) → (B ⟶ D) → Hor A B → Hor C D → Type w
  /-- The identity 2-morphism `1_M` of `D₁` (Shulman line 216), a square over `(𝟙 A, 𝟙 B)`. -/
  idSq : ∀ {A B : D₀} (M : Hor A B), Sq (𝟙 A) (𝟙 B) M M
  /-- The vertical composition `β ∘ α` of 2-morphisms of `D₁` (Shulman lines 199-203), with the
  boundary of the composite given explicitly: for `α : Sq f g M N` and `β : Sq f' g' N P`,
  `vcomp α β hf hg : Sq f'' g'' M P` where `hf : f ≫ f' = f''` and `hg : g ≫ g' = g''` (see the
  module docstring, "Boundaries of vertical composites"; the composite over the literal boundary
  `(f ≫ f', g ≫ g')` is `vcomp α β rfl rfl`). -/
  vcomp : ∀ {A B C D E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f'' : A ⟶ E} {g'' : B ⟶ F} {M : Hor A B} {N : Hor C D} {P : Hor E F},
    Sq f g M N → Sq f' g' N P → f ≫ f' = f'' → g ≫ g' = g'' → Sq f'' g'' M P
  /-- The horizontal unit `U_A : A ⇸ A` (Shulman line 144, `U` on objects; `S(U_A) = T(U_A) = A`,
  lines 152-153, is the type). -/
  unit : ∀ A : D₀, Hor A A
  /-- The unit square `U_f : U_A → U_B` over `(f, f)` of a vertical 1-morphism `f : A ⟶ B`
  (Shulman line 217, `U` on morphisms). -/
  unitSq : ∀ {A B : D₀} (f : A ⟶ B), Sq f f (unit A) (unit B)
  /-- The horizontal composition `M ⊙ N : A ⇸ C` of `M : A ⇸ B` and `N : B ⇸ C`, in diagrammatic
  order (Shulman's `N ⊙ M`, lines 204-205; `⊙` on objects of `D₁`, line 146). -/
  hcomp : ∀ {A B C : D₀}, Hor A B → Hor B C → Hor A C
  /-- The horizontal composition of squares (Shulman lines 206-210; `⊙` on morphisms of `D₁`):
  for `α : Sq f g M M'` and `β : Sq g h N N'` with the common vertical side `g`,
  `hcompSq α β : Sq f h (M ⊙ N) (M' ⊙ N')` (Shulman's `β ⊙ α`). -/
  hcompSq : ∀ {A B C A' B' C' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {M : Hor A B} {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'},
    Sq f g M M' → Sq g h N N' → Sq f h (hcomp M N) (hcomp M' N')

namespace DoubleCategory

/-- Horizontal composition of 1-cells, `M ⊙ N : A ⇸ C` for `M : A ⇸ B`, `N : B ⇸ C`. -/
scoped infixr:80 " ⊙ " => DoubleCategoryStruct.hcomp

/-- Horizontal composition of squares, `α ⊙ₘ β : Sq f h (M ⊙ N) (M' ⊙ N')` for `α : Sq f g M M'`,
`β : Sq g h N N'`. -/
scoped infixr:80 " ⊙ₘ " => DoubleCategoryStruct.hcompSq

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

open DoubleCategoryStruct

/-- The vertical composite of two globular squares (squares over identities, Shulman lines
243-246) is globular: `gcomp α β` is `vcomp α β` over `(𝟙 A, 𝟙 B)`, the composition of the
hom-category of globular squares. -/
abbrev gcomp {A B : D₀} {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P) :
    Sq (𝟙 A) (𝟙 B) M P :=
  vcomp α β (Category.id_comp _) (Category.id_comp _)

/-- A globular isomorphism `M ≅ N` between horizontal 1-cells `M N : A ⇸ B`: a square
`hom : M → N` over `(𝟙 A, 𝟙 B)` with an inverse `inv : N → M` over `(𝟙 A, 𝟙 B)`, the two vertical
composites being identity squares. This is the form of Shulman's constraint isomorphisms `a`,
`l`, `r`, "whose images under `S` and `T` are identities" (Definition 2.1, lines 162-163, and
line 244), and of the components of `F_⊙`, `F_U` of a double functor and of `x`, `u` of a monoidal
double category; it is an isomorphism of the hom-category of globular squares (`gcomp`). -/
structure GlobularIso {A B : D₀} (M N : Hor A B) where
  /-- The forward square. -/
  hom : Sq (𝟙 A) (𝟙 B) M N
  /-- The inverse square. -/
  inv : Sq (𝟙 A) (𝟙 B) N M
  /-- `hom` then `inv` is the identity square of `M`. -/
  hom_inv_id : gcomp hom inv = idSq M
  /-- `inv` then `hom` is the identity square of `N`. -/
  inv_hom_id : gcomp inv hom = idSq N

end DoubleCategory

/-- A (pseudo) double category (Shulman, Definition 2.1, lines 140-167, and lines 175-226) in the
indexed presentation of the node, on the category `D₀` of objects and vertical 1-morphisms: the
data of `DoubleCategoryStruct` with the axioms that make `D₁` a category and `U`, `⊙` functors
(lines 140-146, 199-218), the globular isomorphisms `a`, `l`, `r` (lines 157-163) natural with
respect to all squares (they are natural isomorphisms in `D₁`), and the pentagon and triangle
(lines 163-166). Vertical composition is strict, horizontal composition weak (lines 220-226).

(In the field types the data of the parent is written through its projections,
`DoubleCategoryStruct.Sq` and the like, because inside the declaration the unqualified names are
the parent's fields as local variables, which `GlobularIso` does not accept.) -/
class DoubleCategory (D₀ : Type u) [Category.{v} D₀] extends DoubleCategoryStruct.{w, v'} D₀ where
  /-- `D₁` is a category (line 141): the identity square is a right unit for vertical
  composition, `α ∘ 1_M = α` (`1_M` the identity 2-morphism of `D₁`, line 216). -/
  vcomp_id : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : DoubleCategoryStruct.Hor A B}
    {N : DoubleCategoryStruct.Hor C D} (α : DoubleCategoryStruct.Sq f g M N),
    DoubleCategoryStruct.vcomp α (DoubleCategoryStruct.idSq N)
      (Category.comp_id f) (Category.comp_id g) = α
  /-- `D₁` is a category: the identity square is a left unit, `1_N ∘ α = α`. -/
  id_vcomp : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : DoubleCategoryStruct.Hor A B}
    {N : DoubleCategoryStruct.Hor C D} (α : DoubleCategoryStruct.Sq f g M N),
    DoubleCategoryStruct.vcomp (DoubleCategoryStruct.idSq M) α
      (Category.id_comp f) (Category.id_comp g) = α
  /-- `D₁` is a category: vertical composition is strictly associative (line 220), stated for any
  boundaries `f₁₂ = f₁ ≫ f₂`, `f₂₃ = f₂ ≫ f₃` and `f = f₁₂ ≫ f₃ = f₁ ≫ f₂₃` of the partial and total
  composites (and the same on the right), so that both sides are squares over `(f, g)`. -/
  vcomp_assoc : ∀ {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : D₀} {f₁ : A₁ ⟶ A₂} {g₁ : B₁ ⟶ B₂} {f₂ : A₂ ⟶ A₃}
    {g₂ : B₂ ⟶ B₃} {f₃ : A₃ ⟶ A₄} {g₃ : B₃ ⟶ B₄} {M₁ : DoubleCategoryStruct.Hor A₁ B₁}
    {M₂ : DoubleCategoryStruct.Hor A₂ B₂} {M₃ : DoubleCategoryStruct.Hor A₃ B₃}
    {M₄ : DoubleCategoryStruct.Hor A₄ B₄} (α : DoubleCategoryStruct.Sq f₁ g₁ M₁ M₂)
    (β : DoubleCategoryStruct.Sq f₂ g₂ M₂ M₃) (γ : DoubleCategoryStruct.Sq f₃ g₃ M₃ M₄)
    {f₁₂ : A₁ ⟶ A₃} {g₁₂ : B₁ ⟶ B₃} {f₂₃ : A₂ ⟶ A₄} {g₂₃ : B₂ ⟶ B₄} {f : A₁ ⟶ A₄} {g : B₁ ⟶ B₄}
    (h₁₂ : f₁ ≫ f₂ = f₁₂) (k₁₂ : g₁ ≫ g₂ = g₁₂) (h₂₃ : f₂ ≫ f₃ = f₂₃) (k₂₃ : g₂ ≫ g₃ = g₂₃)
    (h : f₁₂ ≫ f₃ = f) (k : g₁₂ ≫ g₃ = g) (h' : f₁ ≫ f₂₃ = f) (k' : g₁ ≫ g₂₃ = g),
    DoubleCategoryStruct.vcomp (DoubleCategoryStruct.vcomp α β h₁₂ k₁₂) γ h k =
      DoubleCategoryStruct.vcomp α (DoubleCategoryStruct.vcomp β γ h₂₃ k₂₃) h' k'
  /-- `U : D₀ → D₁` is a functor (line 144): `U_{1_A} = 1_{U_A}` (line 218). -/
  unitSq_id : ∀ A : D₀,
    DoubleCategoryStruct.unitSq (𝟙 A) = DoubleCategoryStruct.idSq (DoubleCategoryStruct.unit A)
  /-- `U : D₀ → D₁` is a functor: `U_{g ∘ f} = U_g ∘ U_f`, stated for any `h = f ≫ g`. -/
  unitSq_comp : ∀ {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (hfg : f ≫ g = h),
    DoubleCategoryStruct.unitSq h =
      DoubleCategoryStruct.vcomp (DoubleCategoryStruct.unitSq f) (DoubleCategoryStruct.unitSq g)
        hfg hfg
  /-- `⊙ : D₁ ×_{D₀} D₁ → D₁` is a functor (line 146): it preserves identities,
  `1_M ⊙ 1_N = 1_{M ⊙ N}`. -/
  hcompSq_id : ∀ {A B C : D₀} (M : DoubleCategoryStruct.Hor A B) (N : DoubleCategoryStruct.Hor B C),
    DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.idSq M) (DoubleCategoryStruct.idSq N) =
      DoubleCategoryStruct.idSq (DoubleCategoryStruct.hcomp M N)
  /-- `⊙` is a functor: it preserves vertical composition, which is the interchange law
  (Shulman lines 211-214), in diagrammatic order `(α then α') ⊙ (β then β') = (α ⊙ β) then
  (α' ⊙ β')`, stated for any boundaries `f'' = f ≫ f'`, `g'' = g ≫ g'`, `h'' = h ≫ h'`. -/
  hcompSq_vcomp : ∀ {A B C A' B' C' A'' B'' C'' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {f' : A' ⟶ A''} {g' : B' ⟶ B''} {h' : C' ⟶ C''} {f'' : A ⟶ A''} {g'' : B ⟶ B''} {h'' : C ⟶ C''}
    {M₁ : DoubleCategoryStruct.Hor A B} {M₂ : DoubleCategoryStruct.Hor B C}
    {N₁ : DoubleCategoryStruct.Hor A' B'} {N₂ : DoubleCategoryStruct.Hor B' C'}
    {P₁ : DoubleCategoryStruct.Hor A'' B''} {P₂ : DoubleCategoryStruct.Hor B'' C''}
    (α : DoubleCategoryStruct.Sq f g M₁ N₁) (β : DoubleCategoryStruct.Sq g h M₂ N₂)
    (α' : DoubleCategoryStruct.Sq f' g' N₁ P₁) (β' : DoubleCategoryStruct.Sq g' h' N₂ P₂)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (hh : h ≫ h' = h''),
    DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.vcomp α α' hf hg)
        (DoubleCategoryStruct.vcomp β β' hg hh) =
      DoubleCategoryStruct.vcomp (DoubleCategoryStruct.hcompSq α β)
        (DoubleCategoryStruct.hcompSq α' β') hf hh
  /-- The associator `a : (M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)` (line 159), a globular isomorphism
  (lines 162-163). -/
  associator : ∀ {A B C D : D₀} (M : DoubleCategoryStruct.Hor A B) (N : DoubleCategoryStruct.Hor B C)
    (P : DoubleCategoryStruct.Hor C D),
    DoubleCategory.GlobularIso
      (DoubleCategoryStruct.hcomp (DoubleCategoryStruct.hcomp M N) P)
      (DoubleCategoryStruct.hcomp M (DoubleCategoryStruct.hcomp N P))
  /-- The left unitor `l : U_A ⊙ M ≅ M` for `M : A ⇸ B` (line 160, Shulman's `U_B ⊙ M` in his
  order), a globular isomorphism. -/
  leftUnitor : ∀ {A B : D₀} (M : DoubleCategoryStruct.Hor A B),
    DoubleCategory.GlobularIso (DoubleCategoryStruct.hcomp (DoubleCategoryStruct.unit A) M) M
  /-- The right unitor `r : M ⊙ U_B ≅ M` for `M : A ⇸ B` (line 161, Shulman's `M ⊙ U_A`), a
  globular isomorphism. -/
  rightUnitor : ∀ {A B : D₀} (M : DoubleCategoryStruct.Hor A B),
    DoubleCategory.GlobularIso (DoubleCategoryStruct.hcomp M (DoubleCategoryStruct.unit B)) M

  /-- `a` is natural with respect to all squares (it is a natural isomorphism in `D₁`, line 157):
  for `α : Sq f g M M'`, `β : Sq g h N N'`, `γ : Sq h k P P'`,
  `((α ⊙ β) ⊙ γ) then a_{M', N', P'} = a_{M, N, P} then (α ⊙ (β ⊙ γ))`, both sides over `(f, k)`. -/
  associator_naturality : ∀ {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {k : D ⟶ D'} {M : DoubleCategoryStruct.Hor A B} {N : DoubleCategoryStruct.Hor B C}
    {P : DoubleCategoryStruct.Hor C D} {M' : DoubleCategoryStruct.Hor A' B'}
    {N' : DoubleCategoryStruct.Hor B' C'} {P' : DoubleCategoryStruct.Hor C' D'}
    (α : DoubleCategoryStruct.Sq f g M M') (β : DoubleCategoryStruct.Sq g h N N')
    (γ : DoubleCategoryStruct.Sq h k P P'),
    DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.hcompSq α β) γ)
        (associator M' N' P').hom (Category.comp_id f) (Category.comp_id k) =
      DoubleCategoryStruct.vcomp (associator M N P).hom
        (DoubleCategoryStruct.hcompSq α (DoubleCategoryStruct.hcompSq β γ))
        (Category.id_comp f) (Category.id_comp k)
  /-- `l` is natural with respect to all squares: for `α : Sq f g M M'`,
  `(U_f ⊙ α) then l_{M'} = l_M then α`, both sides over `(f, g)` (the functor `M ↦ U_{S M} ⊙ M`
  acts on `α` by `U_f ⊙ α`). -/
  leftUnitor_naturality : ∀ {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : DoubleCategoryStruct.Hor A B} {M' : DoubleCategoryStruct.Hor A' B'}
    (α : DoubleCategoryStruct.Sq f g M M'),
    DoubleCategoryStruct.vcomp (DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.unitSq f) α)
        (leftUnitor M').hom (Category.comp_id f) (Category.comp_id g) =
      DoubleCategoryStruct.vcomp (leftUnitor M).hom α (Category.id_comp f) (Category.id_comp g)
  /-- `r` is natural with respect to all squares: for `α : Sq f g M M'`,
  `(α ⊙ U_g) then r_{M'} = r_M then α`, both sides over `(f, g)`. -/
  rightUnitor_naturality : ∀ {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : DoubleCategoryStruct.Hor A B} {M' : DoubleCategoryStruct.Hor A' B'}
    (α : DoubleCategoryStruct.Sq f g M M'),
    DoubleCategoryStruct.vcomp (DoubleCategoryStruct.hcompSq α (DoubleCategoryStruct.unitSq g))
        (rightUnitor M').hom (Category.comp_id f) (Category.comp_id g) =
      DoubleCategoryStruct.vcomp (rightUnitor M).hom α (Category.id_comp f) (Category.id_comp g)
  /-- Mac Lane's pentagon (lines 163-166), in the form of Mathlib's `Bicategory.pentagon`:
  `(a_{M,N,P} ⊙ 1_Q) then a_{M,N⊙P,Q} then (1_M ⊙ a_{N,P,Q}) = a_{M⊙N,P,Q} then a_{M,N,P⊙Q}`, globular
  squares `((M ⊙ N) ⊙ P) ⊙ Q → M ⊙ (N ⊙ (P ⊙ Q))`. -/
  pentagon : ∀ {A B C D E : D₀} (M : DoubleCategoryStruct.Hor A B) (N : DoubleCategoryStruct.Hor B C)
    (P : DoubleCategoryStruct.Hor C D) (Q : DoubleCategoryStruct.Hor D E),
    DoubleCategory.gcomp
        (DoubleCategoryStruct.hcompSq (associator M N P).hom (DoubleCategoryStruct.idSq Q))
        (DoubleCategory.gcomp (associator M (DoubleCategoryStruct.hcomp N P) Q).hom
          (DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.idSq M) (associator N P Q).hom)) =
      DoubleCategory.gcomp (associator (DoubleCategoryStruct.hcomp M N) P Q).hom
        (associator M N (DoubleCategoryStruct.hcomp P Q)).hom
  /-- The triangle (lines 163-166), in the form of Mathlib's `Bicategory.triangle`:
  `a_{M,U_B,N} then (1_M ⊙ l_N) = r_M ⊙ 1_N`, globular squares `(M ⊙ U_B) ⊙ N → M ⊙ N`. -/
  triangle : ∀ {A B C : D₀} (M : DoubleCategoryStruct.Hor A B) (N : DoubleCategoryStruct.Hor B C),
    DoubleCategory.gcomp (associator M (DoubleCategoryStruct.unit B) N).hom
        (DoubleCategoryStruct.hcompSq (DoubleCategoryStruct.idSq M) (leftUnitor N).hom) =
      DoubleCategoryStruct.hcompSq (rightUnitor M).hom (DoubleCategoryStruct.idSq N)

namespace DoubleCategory

/-! ### The globular hom-category and the groupoid of globular isomorphisms

The composition `gcomp` of globular squares `M → N` over `(𝟙 A, 𝟙 B)` is unital and associative
(the axioms of `D₁` restricted to globular squares: this is the hom-category `H(D)(A, B)` of the
horizontal bicategory, G4's node `def_horizontal_bicategory`), and the globular isomorphisms form
a groupoid: identity `GlobularIso.refl`, inverse `GlobularIso.symm`, composite `GlobularIso.trans`,
and a globular isomorphism is determined by its forward square (`GlobularIso.ext`). -/

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀] {A B : D₀}

open DoubleCategoryStruct

/-- The identity square is a right unit for `gcomp` (`vcomp_id` on globular squares). -/
@[simp] theorem gcomp_id {M N : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) : gcomp α (idSq N) = α :=
  DoubleCategory.vcomp_id α

/-- The identity square is a left unit for `gcomp` (`id_vcomp` on globular squares). -/
@[simp] theorem id_gcomp {M N : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) : gcomp (idSq M) α = α :=
  DoubleCategory.id_vcomp α

/-- `gcomp` is associative (`vcomp_assoc` on globular squares). -/
@[simp] theorem gcomp_assoc {M N P Q : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P)
    (γ : Sq (𝟙 A) (𝟙 B) P Q) : gcomp (gcomp α β) γ = gcomp α (gcomp β γ) :=
  DoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _

/-- The identity globular isomorphism `M ≅ M`, with both squares `1_M`. -/
def GlobularIso.refl (M : Hor A B) : GlobularIso M M where
  hom := idSq M
  inv := idSq M
  hom_inv_id := gcomp_id _
  inv_hom_id := gcomp_id _

@[simp] theorem GlobularIso.refl_hom (M : Hor A B) : (GlobularIso.refl M).hom = idSq M := rfl
@[simp] theorem GlobularIso.refl_inv (M : Hor A B) : (GlobularIso.refl M).inv = idSq M := rfl

/-- The inverse globular isomorphism `N ≅ M` of `e : M ≅ N`. -/
def GlobularIso.symm {M N : Hor A B} (e : GlobularIso M N) : GlobularIso N M where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

@[simp] theorem GlobularIso.symm_hom {M N : Hor A B} (e : GlobularIso M N) : e.symm.hom = e.inv :=
  rfl
@[simp] theorem GlobularIso.symm_inv {M N : Hor A B} (e : GlobularIso M N) : e.symm.inv = e.hom :=
  rfl

/-- The composite globular isomorphism `M ≅ P` of `e : M ≅ N` and `e' : N ≅ P`: forward square
`gcomp e.hom e'.hom`, inverse `gcomp e'.inv e.inv`. -/
def GlobularIso.trans {M N P : Hor A B} (e : GlobularIso M N) (e' : GlobularIso N P) :
    GlobularIso M P where
  hom := gcomp e.hom e'.hom
  inv := gcomp e'.inv e.inv
  hom_inv_id := by
    rw [gcomp_assoc, ← gcomp_assoc e'.hom, e'.hom_inv_id, id_gcomp, e.hom_inv_id]
  inv_hom_id := by
    rw [gcomp_assoc, ← gcomp_assoc e.inv, e.inv_hom_id, id_gcomp, e'.inv_hom_id]

@[simp] theorem GlobularIso.trans_hom {M N P : Hor A B} (e : GlobularIso M N) (e' : GlobularIso N P) :
    (e.trans e').hom = gcomp e.hom e'.hom := rfl
@[simp] theorem GlobularIso.trans_inv {M N P : Hor A B} (e : GlobularIso M N) (e' : GlobularIso N P) :
    (e.trans e').inv = gcomp e'.inv e.inv := rfl

/-- The inverse square of a globular isomorphism is determined by its forward square. -/
theorem GlobularIso.inv_eq_of_hom_eq {M N : Hor A B} {e e' : GlobularIso M N} (h : e.hom = e'.hom) :
    e.inv = e'.inv := by
  calc e.inv = gcomp e.inv (gcomp e'.hom e'.inv) := by rw [e'.hom_inv_id, gcomp_id]
    _ = gcomp (gcomp e.inv e.hom) e'.inv := by rw [h, gcomp_assoc]
    _ = e'.inv := by rw [e.inv_hom_id, id_gcomp]

/-- Two globular isomorphisms with the same forward square are equal. -/
theorem GlobularIso.ext {M N : Hor A B} {e e' : GlobularIso M N} (h : e.hom = e'.hom) : e = e' := by
  have h' := GlobularIso.inv_eq_of_hom_eq h
  obtain ⟨hom, inv, _, _⟩ := e
  obtain ⟨hom', inv', _, _⟩ := e'
  dsimp only at h h'
  subst h h'
  rfl

end DoubleCategory

end Cattrace
