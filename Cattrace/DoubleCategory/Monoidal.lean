import Mathlib.CategoryTheory.Monoidal.Category
import Cattrace.DoubleCategory.Basic

/-!
# Monoidal double categories

DAG node `def_monoidal_double_category`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.9
(lines 357-377): a monoidal double category is a double category `D` with functors `⊗ : D × D → D`
and `I : * → D` and invertible transformations `⊗ ∘ (Id × ⊗) ≅ ⊗ ∘ (⊗ × Id)`, `⊗ ∘ (Id × I) ≅ Id`,
`⊗ ∘ (I × Id) ≅ Id` "satisfying the usual axioms" (a pseudomonoid in `Dbl`), **unpacked** as
Shulman unpacks it (lines 378-470, items (1)-(6)), which is the form the node takes and this module
states. The paper (Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`) verifies
conditions of this list for its enriched bimodules (lines 2290-2375: "As per [Defn 2.9] there are a
number of axioms to check", line 2343).

## The unpacked definition, in the indexed presentation of `Cattrace.DoubleCategory.Basic`

The class `Cattrace.MonoidalDoubleCategory D₀` lives over `[MonoidalCategory D₀]` and
`[DoubleCategory D₀]` (Mathlib's layering, as `BraidedCategory` over `MonoidalCategory`), so that a
double category receives its monoidal structure as a further instance. Its fields are Shulman's
items, with the horizontal composition `⊙` in the diagrammatic order of `Basic`:

* (1), (3) `D₁` is a monoidal category with `S`, `T` strict monoidal: in the indexed presentation this
  is the tensor `tensorHor : Hor A B → Hor C D → Hor (A ⊗ C) (B ⊗ D)` (`M ⊗ₕ N : A ⊗ C ⇸ B ⊗ D`;
  "`S(M ⊗ N) = S M ⊗ S N`" is the type) and `tensorSq` on squares (a square over `(f, g)` tensored
  with one over `(f', g')` is a square over `(f ⊗ₘ f', g ⊗ₘ g')`, given, as `vcomp` of `Basic` and
  `mapSq` of `Cattrace.DoubleCategory.Functor`, over any boundary with the proofs that it is the
  tensor), functorial (`tensorSq_id`, `tensorSq_vcomp`), with the associator and unitors of `D₁` as
  invertible squares *over those of `D₀`* (`tensorAssociator M N P : SqIso (α_ A C E) (α_ B D F) …`,
  `tensorLeftUnitor`, `tensorRightUnitor`; "`S`, `T` preserve the constraints" is again the type),
  natural in all squares, with the pentagon and the triangle of `D₁`.
* (2) The unit of `D₁` is `U_I`, `I = 𝟙_ D₀` the unit of `D₀`: the unitors are typed
  `U_I ⊗ₕ M ≅ M`, `M ⊗ₕ U_I ≅ M`.
* (4) The globular isomorphisms `interchange M₁ N₁ M₂ N₂ = x : (M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) ≅
  (M₁ ⊙ M₂) ⊗ (N₁ ⊙ N₂)` and `unitInterchange A B = u : U_{A ⊗ B} ≅ U_A ⊗ U_B`, natural in all
  squares and vertical 1-morphisms (`interchange_naturality`, `unitInterchange_naturality`), with
  the three diagrams (4a) `interchange_associator`, (4b) `interchange_rightUnitor`,
  (4c) `interchange_leftUnitor`: the constraint data `F_⊙ = x`, `F_U = u` of the pseudo double
  functor `⊗`, in the directions of `DoubleFunctor.mapHcomp`, `mapUnit`, and with the three axioms
  in the exact shape of `DoubleFunctor.map_associator`, `map_rightUnitor`, `map_leftUnitor`.
* (5) The associator of `⊗` is a transformation of double categories: (5a)
  `tensorAssociator_interchange`, (5b) `tensorAssociator_unitInterchange` (its (T1) and (T2)).
* (6) The unitors of `⊗` are transformations of double categories: (6a)
  `tensorRightUnitor_interchange`, (6b) `tensorRightUnitor_unitInterchange`, (6c)
  `tensorLeftUnitor_interchange`, (6d) `tensorLeftUnitor_unitInterchange`; the unlabeled edge
  `U_I ⊙ U_I → U_I` of Shulman's diagrams is `l_{U_I}` (the node's reading; it equals `r_{U_I}`,
  node `lem_double_category_unitors_equal`).

The pseudomonoid reading, "`⊗ : D × D → D` is a double functor with `F_⊙ = x`, `F_U = u` and
axioms (4a)-(4c), and `a`, `l`, `r` are invertible transformations between its composites with (5),
(6) as their (T1), (T2)", is the node `lem_monoidal_double_category_pseudomonoid`, assembled over
the product double category (`def_double_category_prod`) from the fields here; this module depends
on neither.

## Boundaries

Every axiom is an equation in one type `Sq h k M N`, without `Sq.cast`: where the two sides have
boundaries that agree only by an axiom of the monoidal category `D₀` (the pentagon of `D₁` lies over
the pentagon of `D₀`, the naturality of `a_⊗` over that of `α_`, (5a) and (6a) over `𝟙 ⊗ₘ 𝟙 = 𝟙`), the
field quantifies over a boundary `h` together with the two proofs presenting it, one for each side,
exactly as `vcomp_assoc` of `Basic` does; a user supplies the `D₀` axiom for one of them. The
constraints of `D₁` are `SqIso`s: an invertible square over a pair of isomorphisms of `D₀`, with the
inverse laws witnessed by the laws of the isomorphisms (`GlobularIso` of `Basic` is the case of two
identities).

## Conventions

`M ⊗ₘ N` and `α_`, `λ_`, `ρ_`, `𝟙_` are Mathlib's on `D₀`; `M ⊗ₕ N` (scoped in
`Cattrace.DoubleCategory`) is the tensor of horizontal 1-cells; the names of the double category's
own constraints are written `DoubleCategory.associator`, `DoubleCategory.leftUnitor`,
`DoubleCategory.rightUnitor`. `tensorG α β` is the tensor of two globular squares as a globular square
(the action of `⊗` on the 2-cells of the horizontal bicategory `H(D)`, node
`def_horizontal_bicategory`), and `GlobularIso.tensor` the tensor of two globular isomorphisms
(Shulman's Lemma 3.19, node `shulman_symmetric_3_19`, is about these). Universes as in `Basic`.
Mathlib (v4.35.0) has no double categories and no strict monoidal functors; its `Functor.Monoidal`
(node `mathlib_monoidal_functor`) is what `S`, `T` would be, and here their strictness is the typing.
-/

universe w v' v u

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace

namespace DoubleCategory

open DoubleCategoryStruct

section SqIso

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

/-- An invertible square over a pair of isomorphisms of `D₀`: for `e : A ≅ A'`, `e' : B ≅ B'` and
`M : A ⇸ B`, `N : A' ⇸ B'`, a square `hom : M → N` over `(e.hom, e'.hom)` with an inverse
`inv : N → M` over `(e.inv, e'.inv)`, the two vertical composites being identity squares (over the
boundaries `(𝟙 A, 𝟙 B)`, `(𝟙 A', 𝟙 B')` presented by the laws of `e`, `e'`). This is an isomorphism
of `D₁` whose images under `S`, `T` are `e`, `e'`; the constraint isomorphisms of the monoidal
category `D₁` of a monoidal double category are of this kind (Shulman item (3), lines 384-386:
`S` and `T` "preserve the associativity and unit constraints"). `GlobularIso` is the case
`e = e' = Iso.refl`. -/
structure SqIso {A A' B B' : D₀} (e : A ≅ A') (e' : B ≅ B') (M : Hor A B) (N : Hor A' B') where
  /-- The forward square, over `(e.hom, e'.hom)`. -/
  hom : Sq e.hom e'.hom M N
  /-- The inverse square, over `(e.inv, e'.inv)`. -/
  inv : Sq e.inv e'.inv N M
  /-- `hom` then `inv` is the identity square of `M`. -/
  hom_inv_id : vcomp hom inv e.hom_inv_id e'.hom_inv_id = idSq M
  /-- `inv` then `hom` is the identity square of `N`. -/
  inv_hom_id : vcomp inv hom e.inv_hom_id e'.inv_hom_id = idSq N

/-- The inverse of an invertible square, over the inverse isomorphisms. -/
def SqIso.symm {A A' B B' : D₀} {e : A ≅ A'} {e' : B ≅ B'} {M : Hor A B} {N : Hor A' B'}
    (s : SqIso e e' M N) : SqIso e.symm e'.symm N M where
  hom := s.inv
  inv := s.hom
  hom_inv_id := s.inv_hom_id
  inv_hom_id := s.hom_inv_id

end SqIso

end DoubleCategory

open DoubleCategory DoubleCategoryStruct

/-- A **monoidal double category** (Shulman, Definition 2.9, lines 357-377, in the unpacked form of
lines 378-470, items (1)-(6); the node `def_monoidal_double_category`), on a double category `D` on
`D₀` whose category `D₀` of objects and vertical 1-morphisms is monoidal (item (1) for `D₀`,
Mathlib's `MonoidalCategory`). The fields are, in the indexed presentation:

* (1), (3): the monoidal category `D₁` with `S`, `T` strict monoidal — `tensorHor` (`M ⊗ₕ N`),
  `tensorSq` (the tensor of squares, over `(f ⊗ₘ f', g ⊗ₘ g')`, given over any boundary with the
  proofs that it is the tensor), `tensorSq_id`, `tensorSq_vcomp` (`⊗` is a functor on `D₁`), the
  constraints `tensorAssociator`, `tensorLeftUnitor`, `tensorRightUnitor` as invertible squares over
  the constraints of `D₀` (the strictness of `S`, `T` on the constraints), their naturality in all
  squares, and the pentagon and triangle of `D₁`;
* (2): the unit of `D₁` is `U_I` for `I = 𝟙_ D₀` (the types of the unitors);
* (4): the globular isomorphisms `interchange` (`x`) and `unitInterchange` (`u`), their naturality,
  and the diagrams (4a) `interchange_associator`, (4b) `interchange_rightUnitor`,
  (4c) `interchange_leftUnitor`;
* (5): (5a) `tensorAssociator_interchange`, (5b) `tensorAssociator_unitInterchange`;
* (6): (6a) `tensorRightUnitor_interchange`, (6b) `tensorRightUnitor_unitInterchange`,
  (6c) `tensorLeftUnitor_interchange`, (6d) `tensorLeftUnitor_unitInterchange`.

Each equation is in one type `Sq h k M N`: where its two sides have boundaries equal only by an axiom
of `D₀`, the field quantifies over the boundary and a presenting proof for each side (module
docstring, "Boundaries"). The braided and symmetric notions are the node
`def_symmetric_monoidal_double_category`. -/
class MonoidalDoubleCategory (D₀ : Type u) [Category.{v} D₀] [MonoidalCategory D₀]
    [DoubleCategory.{w, v'} D₀] where
  /-- (1), (3): the tensor `M ⊗ N : A ⊗ C ⇸ B ⊗ D` of horizontal 1-cells `M : A ⇸ B`, `N : C ⇸ D`
  (`⊗` on objects of `D₁`; `S(M ⊗ N) = S M ⊗ S N`, `T(M ⊗ N) = T M ⊗ T N` is the type, line 384). -/
  tensorHor : ∀ {A B C D : D₀}, Hor A B → Hor C D → Hor (A ⊗ C) (B ⊗ D)
  /-- (1), (3): the tensor `α ⊗ β : M ⊗ N → M' ⊗ N'` of squares `α : M → M'` over `(f, g)` and
  `β : N → N'` over `(f', g')` (`⊗` on morphisms of `D₁`), a square over `(f ⊗ₘ f', g ⊗ₘ g')`
  (`S(α ⊗ β) = S α ⊗ S β`), given over any boundary `(h, k)` with the proofs `f ⊗ₘ f' = h`,
  `g ⊗ₘ g' = k`; the literal tensor is `tensorSq α β rfl rfl`. -/
  tensorSq : ∀ {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'},
    Sq f g M M' → Sq f' g' N N' → ∀ {h : A ⊗ C ⟶ A' ⊗ C'} {k : B ⊗ D ⟶ B' ⊗ D'},
    f ⊗ₘ f' = h → g ⊗ₘ g' = k → Sq h k (tensorHor M N) (tensorHor M' N')
  /-- `⊗` is a functor on `D₁`: it preserves identities, `1_M ⊗ 1_N = 1_{M ⊗ N}` (over
  `(𝟙 (A ⊗ C), 𝟙 (B ⊗ D))`, through `𝟙 A ⊗ₘ 𝟙 C = 𝟙 (A ⊗ C)`). -/
  tensorSq_id : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor C D),
    tensorSq (idSq M) (idSq N) (MonoidalCategory.id_tensorHom_id A C)
      (MonoidalCategory.id_tensorHom_id B D) = idSq (tensorHor M N)
  /-- `⊗` is a functor on `D₁`: it preserves vertical composition,
  `(α then α') ⊗ (β then β') = (α ⊗ β) then (α' ⊗ β')`, stated over any boundaries `f₁₂ = f ≫ f₂`,
  `f₁₂' = f' ≫ f₂'` of the composites and any boundary `h` of the whole, presented on the left as
  `f₁₂ ⊗ₘ f₁₂'` and on the right as `(f ⊗ₘ f') ≫ (f₂ ⊗ₘ f₂')` (equal by
  `MonoidalCategory.tensorHom_comp_tensorHom`), and the same on the right-hand sides. -/
  tensorSq_vcomp : ∀ {A B C D A' B' C' D' A'' B'' C'' D'' : D₀}
    {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {f₂ : A' ⟶ A''} {g₂ : B' ⟶ B''} {f₂' : C' ⟶ C''} {g₂' : D' ⟶ D''}
    {f₁₂ : A ⟶ A''} {g₁₂ : B ⟶ B''} {f₁₂' : C ⟶ C''} {g₁₂' : D ⟶ D''}
    {M : Hor A B} {M' : Hor A' B'} {M'' : Hor A'' B''}
    {N : Hor C D} {N' : Hor C' D'} {N'' : Hor C'' D''}
    (α : Sq f g M M') (α' : Sq f₂ g₂ M' M'') (β : Sq f' g' N N') (β' : Sq f₂' g₂' N' N'')
    (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂) (hf' : f' ≫ f₂' = f₁₂') (hg' : g' ≫ g₂' = g₁₂')
    {h : A ⊗ C ⟶ A'' ⊗ C''} {k : B ⊗ D ⟶ B'' ⊗ D''}
    (w₁ : f₁₂ ⊗ₘ f₁₂' = h) (w₂ : g₁₂ ⊗ₘ g₁₂' = k)
    (w₁' : (f ⊗ₘ f') ≫ (f₂ ⊗ₘ f₂') = h) (w₂' : (g ⊗ₘ g') ≫ (g₂ ⊗ₘ g₂') = k),
    tensorSq (vcomp α α' hf hg) (vcomp β β' hf' hg') w₁ w₂ =
      vcomp (tensorSq α β rfl rfl) (tensorSq α' β' rfl rfl) w₁' w₂'
  /-- (1), (3): the associator `a_⊗ : (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` of `D₁`, an invertible square over
  the associators `α_ A C E`, `α_ B D F` of `D₀` (`S`, `T` send it to them, line 385). -/
  tensorAssociator : ∀ {A B C D E F : D₀} (M : Hor A B) (N : Hor C D) (P : Hor E F),
    SqIso (α_ A C E) (α_ B D F) (tensorHor (tensorHor M N) P) (tensorHor M (tensorHor N P))
  /-- (1)-(3): the left unitor `l_⊗ : U_I ⊗ M ≅ M` of `D₁`, with `U_I` the unit of `D₁` (item (2)),
  an invertible square over the left unitors `λ_ A`, `λ_ B` of `D₀`. -/
  tensorLeftUnitor : ∀ {A B : D₀} (M : Hor A B),
    SqIso (λ_ A) (λ_ B) (tensorHor (unit (𝟙_ D₀)) M) M
  /-- (1)-(3): the right unitor `r_⊗ : M ⊗ U_I ≅ M` of `D₁`, an invertible square over the right
  unitors `ρ_ A`, `ρ_ B` of `D₀`. -/
  tensorRightUnitor : ∀ {A B : D₀} (M : Hor A B),
    SqIso (ρ_ A) (ρ_ B) (tensorHor M (unit (𝟙_ D₀))) M
  /-- `a_⊗` is natural in all squares: for `α : M → M'`, `β : N → N'`, `γ : P → P'`,
  `((α ⊗ β) ⊗ γ) then a_⊗ = a_⊗ then (α ⊗ (β ⊗ γ))`, over any boundary `h` presented on the left as
  `((f ⊗ₘ f') ⊗ₘ f'') ≫ (α_ _ _ _).hom` and on the right as `(α_ _ _ _).hom ≫ (f ⊗ₘ (f' ⊗ₘ f''))`
  (equal by `MonoidalCategory.associator_naturality`). -/
  tensorAssociator_naturality : ∀ {A B C D E F A' B' C' D' E' F' : D₀}
    {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'} {f'' : E ⟶ E'} {g'' : F ⟶ F'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} {P : Hor E F} {P' : Hor E' F'}
    (α : Sq f g M M') (β : Sq f' g' N N') (γ : Sq f'' g'' P P')
    {h : (A ⊗ C) ⊗ E ⟶ A' ⊗ (C' ⊗ E')} {k : (B ⊗ D) ⊗ F ⟶ B' ⊗ (D' ⊗ F')}
    (w₁ : ((f ⊗ₘ f') ⊗ₘ f'') ≫ (α_ A' C' E').hom = h)
    (w₂ : ((g ⊗ₘ g') ⊗ₘ g'') ≫ (α_ B' D' F').hom = k)
    (w₁' : (α_ A C E).hom ≫ (f ⊗ₘ (f' ⊗ₘ f'')) = h)
    (w₂' : (α_ B D F).hom ≫ (g ⊗ₘ (g' ⊗ₘ g'')) = k),
    vcomp (tensorSq (tensorSq α β rfl rfl) γ rfl rfl) (tensorAssociator M' N' P').hom w₁ w₂ =
      vcomp (tensorAssociator M N P).hom (tensorSq α (tensorSq β γ rfl rfl) rfl rfl) w₁' w₂'
  /-- `l_⊗` is natural in all squares: for `α : M → M'` over `(f, g)`,
  `(1_{U_I} ⊗ α) then l_⊗ = l_⊗ then α`, over any boundary `h` presented on the left as
  `(𝟙 (𝟙_ D₀) ⊗ₘ f) ≫ (λ_ A').hom` and on the right as `(λ_ A).hom ≫ f` (equal by
  `MonoidalCategory.leftUnitor_naturality` and `id_tensorHom`). -/
  tensorLeftUnitor_naturality : ∀ {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : Hor A B} {M' : Hor A' B'} (α : Sq f g M M')
    {h : 𝟙_ D₀ ⊗ A ⟶ A'} {k : 𝟙_ D₀ ⊗ B ⟶ B'}
    (w₁ : (𝟙 (𝟙_ D₀) ⊗ₘ f) ≫ (λ_ A').hom = h) (w₂ : (𝟙 (𝟙_ D₀) ⊗ₘ g) ≫ (λ_ B').hom = k)
    (w₁' : (λ_ A).hom ≫ f = h) (w₂' : (λ_ B).hom ≫ g = k),
    vcomp (tensorSq (idSq (unit (𝟙_ D₀))) α rfl rfl) (tensorLeftUnitor M').hom w₁ w₂ =
      vcomp (tensorLeftUnitor M).hom α w₁' w₂'
  /-- `r_⊗` is natural in all squares: for `α : M → M'` over `(f, g)`,
  `(α ⊗ 1_{U_I}) then r_⊗ = r_⊗ then α`, over any boundary `h` presented on the left as
  `(f ⊗ₘ 𝟙 (𝟙_ D₀)) ≫ (ρ_ A').hom` and on the right as `(ρ_ A).hom ≫ f` (equal by
  `MonoidalCategory.rightUnitor_naturality` and `tensorHom_id`). -/
  tensorRightUnitor_naturality : ∀ {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : Hor A B} {M' : Hor A' B'} (α : Sq f g M M')
    {h : A ⊗ 𝟙_ D₀ ⟶ A'} {k : B ⊗ 𝟙_ D₀ ⟶ B'}
    (w₁ : (f ⊗ₘ 𝟙 (𝟙_ D₀)) ≫ (ρ_ A').hom = h) (w₂ : (g ⊗ₘ 𝟙 (𝟙_ D₀)) ≫ (ρ_ B').hom = k)
    (w₁' : (ρ_ A).hom ≫ f = h) (w₂' : (ρ_ B).hom ≫ g = k),
    vcomp (tensorSq α (idSq (unit (𝟙_ D₀))) rfl rfl) (tensorRightUnitor M').hom w₁ w₂ =
      vcomp (tensorRightUnitor M).hom α w₁' w₂'
  /-- The pentagon of `D₁` (item (1)), in the form of Mathlib's `MonoidalCategory.pentagon`:
  `(a_⊗ ⊗ 1_Q) then a_⊗ then (1_M ⊗ a_⊗) = a_⊗ then a_⊗`, squares `((M ⊗ N) ⊗ P) ⊗ Q →
  M ⊗ (N ⊗ (P ⊗ Q))` over any boundary `h` presented on the left as
  `(((α_ A B C).hom ⊗ₘ 𝟙 E) ≫ (α_ A (B ⊗ C) E).hom) ≫ (𝟙 A ⊗ₘ (α_ B C E).hom)` and on the right as
  `(α_ (A ⊗ B) C E).hom ≫ (α_ A B (C ⊗ E)).hom` (equal by the pentagon of `D₀`). -/
  tensor_pentagon : ∀ {A A' B B' C C' E E' : D₀} (M : Hor A A') (N : Hor B B') (P : Hor C C')
    (Q : Hor E E')
    {h : ((A ⊗ B) ⊗ C) ⊗ E ⟶ A ⊗ (B ⊗ (C ⊗ E))} {k : ((A' ⊗ B') ⊗ C') ⊗ E' ⟶ A' ⊗ (B' ⊗ (C' ⊗ E'))}
    (w₁ : (((α_ A B C).hom ⊗ₘ 𝟙 E) ≫ (α_ A (B ⊗ C) E).hom) ≫ (𝟙 A ⊗ₘ (α_ B C E).hom) = h)
    (w₂ : (((α_ A' B' C').hom ⊗ₘ 𝟙 E') ≫ (α_ A' (B' ⊗ C') E').hom) ≫
      (𝟙 A' ⊗ₘ (α_ B' C' E').hom) = k)
    (w₁' : (α_ (A ⊗ B) C E).hom ≫ (α_ A B (C ⊗ E)).hom = h)
    (w₂' : (α_ (A' ⊗ B') C' E').hom ≫ (α_ A' B' (C' ⊗ E')).hom = k),
    vcomp (vcomp (tensorSq (tensorAssociator M N P).hom (idSq Q) rfl rfl)
        (tensorAssociator M (tensorHor N P) Q).hom rfl rfl)
      (tensorSq (idSq M) (tensorAssociator N P Q).hom rfl rfl) w₁ w₂ =
    vcomp (tensorAssociator (tensorHor M N) P Q).hom
      (tensorAssociator M N (tensorHor P Q)).hom w₁' w₂'
  /-- The triangle of `D₁` (item (1)), in the form of Mathlib's `MonoidalCategory.triangle`:
  `a_⊗ then (1_M ⊗ l_⊗) = r_⊗ ⊗ 1_N`, squares `(M ⊗ U_I) ⊗ N → M ⊗ N` over any boundary `h`
  presented on the left as `(α_ A (𝟙_ D₀) C).hom ≫ (𝟙 A ⊗ₘ (λ_ C).hom)` and on the right as
  `(ρ_ A).hom ⊗ₘ 𝟙 C` (equal by the triangle of `D₀`). -/
  tensor_triangle : ∀ {A A' C C' : D₀} (M : Hor A A') (N : Hor C C')
    {h : (A ⊗ 𝟙_ D₀) ⊗ C ⟶ A ⊗ C} {k : (A' ⊗ 𝟙_ D₀) ⊗ C' ⟶ A' ⊗ C'}
    (w₁ : (α_ A (𝟙_ D₀) C).hom ≫ (𝟙 A ⊗ₘ (λ_ C).hom) = h)
    (w₂ : (α_ A' (𝟙_ D₀) C').hom ≫ (𝟙 A' ⊗ₘ (λ_ C').hom) = k)
    (w₁' : (ρ_ A).hom ⊗ₘ 𝟙 C = h) (w₂' : (ρ_ A').hom ⊗ₘ 𝟙 C' = k),
    vcomp (tensorAssociator M (unit (𝟙_ D₀)) N).hom
        (tensorSq (idSq M) (tensorLeftUnitor N).hom rfl rfl) w₁ w₂ =
      tensorSq (tensorRightUnitor M).hom (idSq N) w₁' w₂'
  /-- (4): the interchange `x : (M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) ≅ (M₁ ⊙ M₂) ⊗ (N₁ ⊙ N₂)` of `⊗` and `⊙`
  (lines 388-390), a globular isomorphism; the constraint `F_⊙` of the double functor `⊗` (in the
  direction `F M ⊙ F N → F(M ⊙ N)` of `DoubleFunctor.mapHcomp`), the tensorator of `⊗` on `H(D)`
  being its inverse (node `shulman_symmetric_4_1`). -/
  interchange : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : D₀} (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃)
    (N₂ : Hor B₂ B₃),
    GlobularIso (hcomp (tensorHor M₁ N₁) (tensorHor M₂ N₂)) (tensorHor (hcomp M₁ M₂) (hcomp N₁ N₂))
  /-- (4): the unit interchange `u : U_{A ⊗ B} ≅ U_A ⊗ U_B` (line 391), a globular isomorphism; the
  constraint `F_U` of the double functor `⊗` (direction of `DoubleFunctor.mapUnit`). -/
  unitInterchange : ∀ (A B : D₀), GlobularIso (unit (A ⊗ B)) (tensorHor (unit A) (unit B))
  /-- `x` is natural in all squares (it is a natural transformation, the constraint of a pseudo double
  functor): for `α₁ : M₁ → M₁'`, `α₂ : M₂ → M₂'`, `β₁ : N₁ → N₁'`, `β₂ : N₂ → N₂'` with matching
  vertical sides, `((α₁ ⊗ β₁) ⊙ (α₂ ⊗ β₂)) then x = x then ((α₁ ⊙ α₂) ⊗ (β₁ ⊙ β₂))`, both sides over
  `(f₁ ⊗ₘ g₁, f₃ ⊗ₘ g₃)` (the shape of `DoubleFunctor.mapHcomp_naturality`). -/
  interchange_naturality : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ A₁' A₂' A₃' B₁' B₂' B₃' : D₀}
    {f₁ : A₁ ⟶ A₁'} {f₂ : A₂ ⟶ A₂'} {f₃ : A₃ ⟶ A₃'} {g₁ : B₁ ⟶ B₁'} {g₂ : B₂ ⟶ B₂'} {g₃ : B₃ ⟶ B₃'}
    {M₁ : Hor A₁ A₂} {M₂ : Hor A₂ A₃} {N₁ : Hor B₁ B₂} {N₂ : Hor B₂ B₃}
    {M₁' : Hor A₁' A₂'} {M₂' : Hor A₂' A₃'} {N₁' : Hor B₁' B₂'} {N₂' : Hor B₂' B₃'}
    (α₁ : Sq f₁ f₂ M₁ M₁') (α₂ : Sq f₂ f₃ M₂ M₂') (β₁ : Sq g₁ g₂ N₁ N₁') (β₂ : Sq g₂ g₃ N₂ N₂'),
    vcomp (hcompSq (tensorSq α₁ β₁ rfl rfl) (tensorSq α₂ β₂ rfl rfl))
        (interchange M₁' N₁' M₂' N₂').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (interchange M₁ N₁ M₂ N₂).hom (tensorSq (hcompSq α₁ α₂) (hcompSq β₁ β₂) rfl rfl)
        (Category.id_comp _) (Category.id_comp _)
  /-- `u` is natural in vertical 1-morphisms: for `f : A ⟶ A'`, `g : B ⟶ B'`,
  `U_{f ⊗ₘ g} then u = u then (U_f ⊗ U_g)`, both sides over `(f ⊗ₘ g, f ⊗ₘ g)` (the shape of
  `DoubleFunctor.mapUnit_naturality`). -/
  unitInterchange_naturality : ∀ {A B A' B' : D₀} (f : A ⟶ A') (g : B ⟶ B'),
    vcomp (unitSq (f ⊗ₘ g)) (unitInterchange A' B').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (unitInterchange A B).hom (tensorSq (unitSq f) (unitSq g) rfl rfl)
        (Category.id_comp _) (Category.id_comp _)
  /-- (4a), the first diagram of item (4) (lines 393-400): `(x ⊙ 1) then x then (a ⊗ a) =
  a then (1 ⊙ x) then x`, globular squares `((M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)) ⊙ (M₃ ⊗ N₃) →
  (M₁ ⊙ (M₂ ⊙ M₃)) ⊗ (N₁ ⊙ (N₂ ⊙ N₃))`, `a` the associator of `⊙` (the associativity axiom of the
  double functor `⊗`, the shape of `DoubleFunctor.map_associator`). -/
  interchange_associator : ∀ {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : D₀} (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂)
    (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) (M₃ : Hor A₃ A₄) (N₃ : Hor B₃ B₄),
    gcomp (hcompSq (interchange M₁ N₁ M₂ N₂).hom (idSq (tensorHor M₃ N₃)))
        (gcomp (interchange (hcomp M₁ M₂) (hcomp N₁ N₂) M₃ N₃).hom
          (tensorSq (DoubleCategory.associator M₁ M₂ M₃).hom
            (DoubleCategory.associator N₁ N₂ N₃).hom
            (MonoidalCategory.id_tensorHom_id A₁ B₁) (MonoidalCategory.id_tensorHom_id A₄ B₄))) =
      gcomp (DoubleCategory.associator (tensorHor M₁ N₁) (tensorHor M₂ N₂) (tensorHor M₃ N₃)).hom
        (gcomp (hcompSq (idSq (tensorHor M₁ N₁)) (interchange M₂ N₂ M₃ N₃).hom)
          (interchange M₁ N₁ (hcomp M₂ M₃) (hcomp N₂ N₃)).hom)
  /-- (4b), the second diagram of item (4) (lines 401-404): `(1 ⊙ u) then x then (r ⊗ r) = r`,
  globular squares `(M ⊗ N) ⊙ U_{B ⊗ D} → M ⊗ N` (the right unit axiom of the double functor `⊗`,
  the shape of `DoubleFunctor.map_rightUnitor`). -/
  interchange_rightUnitor : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor C D),
    gcomp (hcompSq (idSq (tensorHor M N)) (unitInterchange B D).hom)
        (gcomp (interchange M N (unit B) (unit D)).hom
          (tensorSq (DoubleCategory.rightUnitor M).hom (DoubleCategory.rightUnitor N).hom
            (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D))) =
      (DoubleCategory.rightUnitor (tensorHor M N)).hom
  /-- (4c), the third diagram of item (4) (lines 405-408): `(u ⊙ 1) then x then (l ⊗ l) = l`,
  globular squares `U_{A ⊗ C} ⊙ (M ⊗ N) → M ⊗ N` (the left unit axiom of the double functor `⊗`,
  the shape of `DoubleFunctor.map_leftUnitor`). -/
  interchange_leftUnitor : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor C D),
    gcomp (hcompSq (unitInterchange A C).hom (idSq (tensorHor M N)))
        (gcomp (interchange (unit A) (unit C) M N).hom
          (tensorSq (DoubleCategory.leftUnitor M).hom (DoubleCategory.leftUnitor N).hom
            (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D))) =
      (DoubleCategory.leftUnitor (tensorHor M N)).hom
  /-- (5a), the first diagram of item (5) (lines 411-419), the associator of `⊗` being a
  transformation of double categories ((T1) for `a_⊗ : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)`):
  `x then (x ⊗ 1) then a_⊗ = (a_⊗ ⊙ a_⊗) then x then (1 ⊗ x)`, squares
  `((M₁ ⊗ N₁) ⊗ P₁) ⊙ ((M₂ ⊗ N₂) ⊗ P₂) → (M₁ ⊙ M₂) ⊗ ((N₁ ⊙ N₂) ⊗ (P₁ ⊙ P₂))` over
  `((α_ A₁ B₁ C₁).hom, (α_ A₃ B₃ C₃).hom)`. -/
  tensorAssociator_interchange : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : D₀} (M₁ : Hor A₁ A₂)
    (N₁ : Hor B₁ B₂) (P₁ : Hor C₁ C₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) (P₂ : Hor C₂ C₃),
    vcomp (gcomp (interchange (tensorHor M₁ N₁) P₁ (tensorHor M₂ N₂) P₂).hom
          (tensorSq (interchange M₁ N₁ M₂ N₂).hom (idSq (hcomp P₁ P₂))
            (MonoidalCategory.id_tensorHom_id (A₁ ⊗ B₁) C₁)
            (MonoidalCategory.id_tensorHom_id (A₃ ⊗ B₃) C₃)))
        (tensorAssociator (hcomp M₁ M₂) (hcomp N₁ N₂) (hcomp P₁ P₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorAssociator M₁ N₁ P₁).hom (tensorAssociator M₂ N₂ P₂).hom)
        (gcomp (interchange M₁ (tensorHor N₁ P₁) M₂ (tensorHor N₂ P₂)).hom
          (tensorSq (idSq (hcomp M₁ M₂)) (interchange N₁ P₁ N₂ P₂).hom
            (MonoidalCategory.id_tensorHom_id A₁ (B₁ ⊗ C₁))
            (MonoidalCategory.id_tensorHom_id A₃ (B₃ ⊗ C₃))))
        (Category.comp_id _) (Category.comp_id _)
  /-- (5b), the second diagram of item (5) (lines 420-424), (T2) for the associator of `⊗`:
  `u then (u ⊗ 1) then a_⊗ = U_{α_} then u then (1 ⊗ u)`, squares
  `U_{(A ⊗ B) ⊗ C} → U_A ⊗ (U_B ⊗ U_C)` over `((α_ A B C).hom, (α_ A B C).hom)`. -/
  tensorAssociator_unitInterchange : ∀ (A B C : D₀),
    vcomp (gcomp (unitInterchange (A ⊗ B) C).hom
          (tensorSq (unitInterchange A B).hom (idSq (unit C))
            (MonoidalCategory.id_tensorHom_id (A ⊗ B) C)
            (MonoidalCategory.id_tensorHom_id (A ⊗ B) C)))
        (tensorAssociator (unit A) (unit B) (unit C)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (α_ A B C).hom)
        (gcomp (unitInterchange A (B ⊗ C)).hom
          (tensorSq (idSq (unit A)) (unitInterchange B C).hom
            (MonoidalCategory.id_tensorHom_id A (B ⊗ C))
            (MonoidalCategory.id_tensorHom_id A (B ⊗ C))))
        (Category.comp_id _) (Category.comp_id _)
  /-- (6a), the first diagram of item (6) (lines 427-431), (T1) for the right unitor
  `r_⊗ : ⊗ ∘ (1, I) ⇒ 1`: `x then (1 ⊗ l_{U_I}) then r_⊗ = r_⊗ ⊙ r_⊗`, squares
  `(M ⊗ U_I) ⊙ (N ⊗ U_I) → M ⊙ N` over `((ρ_ A).hom, (ρ_ C).hom)`; `l_{U_I} : U_I ⊙ U_I ≅ U_I` is the
  unlabeled edge of Shulman's diagram. -/
  tensorRightUnitor_interchange : ∀ {A B C : D₀} (M : Hor A B) (N : Hor B C),
    vcomp (gcomp (interchange M (unit (𝟙_ D₀)) N (unit (𝟙_ D₀))).hom
          (tensorSq (idSq (hcomp M N)) (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom
            (MonoidalCategory.id_tensorHom_id A (𝟙_ D₀))
            (MonoidalCategory.id_tensorHom_id C (𝟙_ D₀))))
        (tensorRightUnitor (hcomp M N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (tensorRightUnitor M).hom (tensorRightUnitor N).hom
  /-- (6b), the second diagram of item (6) (lines 432-434), (T2) for the right unitor of `⊗`:
  `u then r_⊗ = U_{ρ_}`, squares `U_{A ⊗ I} → U_A` over `((ρ_ A).hom, (ρ_ A).hom)`. -/
  tensorRightUnitor_unitInterchange : ∀ (A : D₀),
    vcomp (unitInterchange A (𝟙_ D₀)).hom (tensorRightUnitor (unit A)).hom
        (Category.id_comp _) (Category.id_comp _) =
      unitSq (ρ_ A).hom
  /-- (6c), the third diagram of item (6) (lines 435-439), (T1) for the left unitor
  `l_⊗ : ⊗ ∘ (I, 1) ⇒ 1`: `x then (l_{U_I} ⊗ 1) then l_⊗ = l_⊗ ⊙ l_⊗`, squares
  `(U_I ⊗ M) ⊙ (U_I ⊗ N) → M ⊙ N` over `((λ_ A).hom, (λ_ C).hom)`. -/
  tensorLeftUnitor_interchange : ∀ {A B C : D₀} (M : Hor A B) (N : Hor B C),
    vcomp (gcomp (interchange (unit (𝟙_ D₀)) M (unit (𝟙_ D₀)) N).hom
          (tensorSq (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom (idSq (hcomp M N))
            (MonoidalCategory.id_tensorHom_id (𝟙_ D₀) A)
            (MonoidalCategory.id_tensorHom_id (𝟙_ D₀) C)))
        (tensorLeftUnitor (hcomp M N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (tensorLeftUnitor M).hom (tensorLeftUnitor N).hom
  /-- (6d), the fourth diagram of item (6) (lines 440-442), (T2) for the left unitor of `⊗`:
  `u then l_⊗ = U_{λ_}`, squares `U_{I ⊗ A} → U_A` over `((λ_ A).hom, (λ_ A).hom)`. -/
  tensorLeftUnitor_unitInterchange : ∀ (A : D₀),
    vcomp (unitInterchange (𝟙_ D₀) A).hom (tensorLeftUnitor (unit A)).hom
        (Category.id_comp _) (Category.id_comp _) =
      unitSq (λ_ A).hom

namespace DoubleCategory

/-- The tensor `M ⊗ₕ N : A ⊗ C ⇸ B ⊗ D` of horizontal 1-cells of a monoidal double category. -/
scoped infixr:70 " ⊗ₕ " => MonoidalDoubleCategory.tensorHor

end DoubleCategory

namespace MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

section Boundaries

variable {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
  {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'}

/-- `tensorSq α β hf hg` is the transport of the literal tensor `tensorSq α β rfl rfl` along the
boundary equalities, realized as in `Basic` by a vertical composite with an identity square (the
analogue of `DoubleFunctor.mapSq_eq_vcomp_idSq`). -/
theorem tensorSq_eq_vcomp_idSq (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ A' ⊗ C'} {k : B ⊗ D ⟶ B' ⊗ D'} (hf : f ⊗ₘ f' = h) (hg : g ⊗ₘ g' = k) :
    tensorSq α β hf hg =
      vcomp (tensorSq α β rfl rfl) (idSq (M' ⊗ₕ N'))
        ((Category.comp_id _).trans hf) ((Category.comp_id _).trans hg) := by
  subst hf hg
  exact (DoubleCategory.vcomp_id _).symm

/-- `tensorSq_vcomp` at arbitrary boundaries of the two factors and of the whole: whatever proofs
present the boundaries, `(α then α') ⊗ (β then β') = (α ⊗ β) then (α' ⊗ β')` (by `subst`; the
analogue of `DoubleFunctor.mapSq_vcomp'`). -/
theorem tensorSq_vcomp' {A'' B'' C'' D'' : D₀} {f₂ : A' ⟶ A''} {g₂ : B' ⟶ B''} {f₂' : C' ⟶ C''}
    {g₂' : D' ⟶ D''} {f₁₂ : A ⟶ A''} {g₁₂ : B ⟶ B''} {f₁₂' : C ⟶ C''} {g₁₂' : D ⟶ D''}
    {M'' : Hor A'' B''} {N'' : Hor C'' D''}
    (α : Sq f g M M') (α' : Sq f₂ g₂ M' M'') (β : Sq f' g' N N') (β' : Sq f₂' g₂' N' N'')
    (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂) (hf' : f' ≫ f₂' = f₁₂') (hg' : g' ≫ g₂' = g₁₂')
    {a : A ⊗ C ⟶ A' ⊗ C'} {b : B ⊗ D ⟶ B' ⊗ D'} {a' : A' ⊗ C' ⟶ A'' ⊗ C''} {b' : B' ⊗ D' ⟶ B'' ⊗ D''}
    {c : A ⊗ C ⟶ A'' ⊗ C''} {d : B ⊗ D ⟶ B'' ⊗ D''}
    (h₁ : f ⊗ₘ f' = a) (k₁ : g ⊗ₘ g' = b) (h₂ : f₂ ⊗ₘ f₂' = a') (k₂ : g₂ ⊗ₘ g₂' = b')
    (h₃ : a ≫ a' = c) (k₃ : b ≫ b' = d) (h : f₁₂ ⊗ₘ f₁₂' = c) (k : g₁₂ ⊗ₘ g₁₂' = d) :
    tensorSq (vcomp α α' hf hg) (vcomp β β' hf' hg') h k =
      vcomp (tensorSq α β h₁ k₁) (tensorSq α' β' h₂ k₂) h₃ k₃ := by
  subst h₁ k₁ h₂ k₂ h₃ k₃
  exact tensorSq_vcomp α α' β β' hf hg hf' hg' h k rfl rfl

end Boundaries

section Globular

variable {A B C D : D₀}

/-- The tensor of two globular squares as a globular square, `α ⊗ β : M ⊗ₕ N → M' ⊗ₕ N'` over
`(𝟙 (A ⊗ C), 𝟙 (B ⊗ D))` (through `𝟙 ⊗ₘ 𝟙 = 𝟙`): the action of `⊗` on the 2-cells of the horizontal
bicategory `H(D)`, and the `θ ⊗ θ'` of Shulman's Lemma 3.19 (node `shulman_symmetric_3_19`). -/
def tensorG {M M' : Hor A B} {N N' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (β : Sq (𝟙 C) (𝟙 D) N N') : Sq (𝟙 (A ⊗ C)) (𝟙 (B ⊗ D)) (M ⊗ₕ N) (M' ⊗ₕ N') :=
  tensorSq α β (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D)

@[simp] theorem tensorG_idSq (M : Hor A B) (N : Hor C D) :
    tensorG (idSq M) (idSq N) = idSq (M ⊗ₕ N) :=
  tensorSq_id M N

/-- `⊗` is functorial on globular squares: `(α then α') ⊗ (β then β') = (α ⊗ β) then (α' ⊗ β')`. -/
theorem tensorG_gcomp {M M' M'' : Hor A B} {N N' N'' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (α' : Sq (𝟙 A) (𝟙 B) M' M'') (β : Sq (𝟙 C) (𝟙 D) N N') (β' : Sq (𝟙 C) (𝟙 D) N' N'') :
    tensorG (gcomp α α') (gcomp β β') = gcomp (tensorG α β) (tensorG α' β') :=
  tensorSq_vcomp' α α' β β' (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (MonoidalCategory.id_tensorHom_id A C)
    (MonoidalCategory.id_tensorHom_id B D) (MonoidalCategory.id_tensorHom_id A C)
    (MonoidalCategory.id_tensorHom_id B D) (Category.id_comp _) (Category.id_comp _)
    (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D)

end Globular

end MonoidalDoubleCategory

namespace DoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀] {A B C D : D₀}

/-- The tensor `e ⊗ e' : M ⊗ₕ N ≅ M' ⊗ₕ N'` of two globular isomorphisms, with squares
`tensorG e.hom e'.hom` and `tensorG e.inv e'.inv` (functoriality of `⊗` on globular squares). -/
def GlobularIso.tensor {M M' : Hor A B} {N N' : Hor C D} (e : GlobularIso M M')
    (e' : GlobularIso N N') : GlobularIso (M ⊗ₕ N) (M' ⊗ₕ N') where
  hom := MonoidalDoubleCategory.tensorG e.hom e'.hom
  inv := MonoidalDoubleCategory.tensorG e.inv e'.inv
  hom_inv_id := by
    rw [← MonoidalDoubleCategory.tensorG_gcomp, e.hom_inv_id, e'.hom_inv_id,
      MonoidalDoubleCategory.tensorG_idSq]
  inv_hom_id := by
    rw [← MonoidalDoubleCategory.tensorG_gcomp, e.inv_hom_id, e'.inv_hom_id,
      MonoidalDoubleCategory.tensorG_idSq]

@[simp] theorem GlobularIso.tensor_hom {M M' : Hor A B} {N N' : Hor C D} (e : GlobularIso M M')
    (e' : GlobularIso N N') : (e.tensor e').hom = MonoidalDoubleCategory.tensorG e.hom e'.hom :=
  rfl

@[simp] theorem GlobularIso.tensor_inv {M M' : Hor A B} {N N' : Hor C D} (e : GlobularIso M M')
    (e' : GlobularIso N N') : (e.tensor e').inv = MonoidalDoubleCategory.tensorG e.inv e'.inv :=
  rfl

end DoubleCategory

end Cattrace
