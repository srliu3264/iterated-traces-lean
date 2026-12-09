import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Cattrace.DoubleCategory.Monoidal

/-!
# Symmetric monoidal double categories

DAG node `def_symmetric_monoidal_double_category`: Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`),
Definition 2.9 (lines 371-377): a monoidal double category with "a braiding isomorphism
`⊗ ≅ ⊗ ∘ τ` (where `τ : D × D ≅ D × D` is the twist) satisfying the usual axioms" is braided or
symmetric "according to whether or not the braiding is self-inverse"; **unpacked** as Shulman
unpacks it (lines 471-498, items (7)-(10)), which is the form the node takes and this module states.
The paper (Campbell–Ponto) states Shulman's Theorem 5.1 for symmetric monoidal double categories
(`iterated_traces.tex`, line 2253) and its Section 8 bicategories arise this way.

## The unpacked definition

The class `Cattrace.SymmetricMonoidalDoubleCategory D₀` lives over `[SymmetricCategory D₀]` and
`[MonoidalDoubleCategory D₀]` (`Cattrace.DoubleCategory.Monoidal`): `D₀` is symmetric monoidal
(items (7) and (10) for `D₀`, Mathlib's `SymmetricCategory`, which extends `BraidedCategory`), and
the fields are the remaining items, in the indexed presentation and the witnessed-boundary style of
`Monoidal`:

* (7), (8) `D₁` is braided with `S`, `T` strict braided: the braiding `s_{M,N} : M ⊗ N ≅ N ⊗ M` of
  `D₁` is an invertible square over the braidings `β_ A C`, `β_ B D` of `D₀`
  (`tensorBraiding M N : SqIso (β_ A C) (β_ B D) (M ⊗ₕ N) (N ⊗ₕ M)`; "`S`, `T` preserve the
  braidings" is the type), natural in all squares (`tensorBraiding_naturality`), with the two
  hexagons of `D₁` (`tensor_hexagon_forward`, `tensor_hexagon_reverse`, in the forms of Mathlib's
  `BraidedCategory.hexagon_forward`, `hexagon_reverse`).
* (9) The braiding is a transformation of double categories `⊗ ⇒ ⊗ ∘ τ`: (9a)
  `tensorBraiding_interchange` and (9b) `tensorBraiding_unitInterchange` (its (T1) and (T2); its
  naturality in squares is `tensorBraiding_naturality`), with the interchange `x` and `u` of
  `Monoidal` in the directions of item (4), as the node reads Shulman's two squares.
* (10) `D₁` is symmetric: `tensor_symmetry`, `s_{M,N}` then `s_{N,M}` is the identity square (over
  the symmetry of `D₀`).

The braided notion without (10) is not a node of its own (the targets use only the symmetric one),
so this class asks for `D₀` symmetric and `D₁` symmetric at once. The pseudomonoid reading, "`s` is
an invertible transformation `⊗ ⇒ ⊗ ∘ τ` between double functors over `D × D`", is part (d) of the
node `lem_monoidal_double_category_pseudomonoid`, assembled from these fields; this module depends
on neither the product double category nor the transformations.

## Boundaries and conventions

As in `Monoidal`: every axiom is an equation in one type `Sq h k M N` without `Sq.cast`; where the two
sides have boundaries equal only by an axiom of `D₀` (the hexagons of `D₁` over the hexagons of `D₀`,
the naturality of `s_⊗` over `braiding_naturality`, the symmetry of `D₁` over `symmetry`), the field
quantifies over the boundary and a presenting proof for each side, or takes the `D₀` axiom as the
witness of `vcomp`. `β_` is Mathlib's braiding on `D₀`; `M ⊗ₕ N`, `tensorSq`, `interchange`,
`unitInterchange`, `tensorAssociator` are those of `Cattrace.DoubleCategory.Monoidal`. The module is
named `SymmetricMonoidal` (the node's `lean_proposal` said `Symmetric.lean`) so that its name says
what it adds to `Monoidal`. Mathlib (v4.35.0) has no double categories and no strict braided
monoidal functors.
-/

universe w v' v u

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct MonoidalDoubleCategory

/-- A **symmetric monoidal double category** (Shulman, Definition 2.9, lines 371-377, unpacked in
items (7)-(10), lines 471-498; the node `def_symmetric_monoidal_double_category`): a monoidal double
category (`Cattrace.MonoidalDoubleCategory`) on a symmetric monoidal `D₀` (items (7), (10) for `D₀`)
with, in the indexed presentation:

* (7), (8): the braiding `s_{M,N}` of `D₁` as an invertible square `tensorBraiding M N` over the
  braidings of `D₀` (`S`, `T` strict braided), its naturality in all squares, and the two hexagons
  of `D₁`;
* (9): (9a) `tensorBraiding_interchange`, (9b) `tensorBraiding_unitInterchange` — the braiding is a
  transformation of double categories;
* (10): `tensor_symmetry` — the braiding of `D₁` is self-inverse.

Each equation is in one type `Sq h k M N`, the axioms of `D₀` entering only as boundary witnesses. -/
class SymmetricMonoidalDoubleCategory (D₀ : Type u) [Category.{v} D₀] [MonoidalCategory D₀]
    [SymmetricCategory D₀] [DoubleCategory.{w, v'} D₀] [MonoidalDoubleCategory.{w, v'} D₀] where
  /-- (7), (8): the braiding `s_{M,N} : M ⊗ N ≅ N ⊗ M` of `D₁` for `M : A ⇸ B`, `N : C ⇸ D`
  (line 473), an invertible square over the braidings `β_ A C`, `β_ B D` of `D₀` (`S` and `T`
  "preserve the braidings", lines 474-475). -/
  tensorBraiding : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor C D),
    SqIso (β_ A C) (β_ B D) (tensorHor M N) (tensorHor N M)
  /-- `s_⊗` is natural in all squares (it is a natural isomorphism in `D₁`): for `α : M → M'` over
  `(f, g)` and `β : N → N'` over `(f', g')`, `(α ⊗ β) then s_{M',N'} = s_{M,N} then (β ⊗ α)`, over any
  boundary `h` presented on the left as `(f ⊗ₘ f') ≫ (β_ A' C').hom` and on the right as
  `(β_ A C).hom ≫ (f' ⊗ₘ f)` (equal by `BraidedCategory.braiding_naturality`). -/
  tensorBraiding_naturality : ∀ {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {f' : C ⟶ C'} {g' : D ⟶ D'} {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'}
    (α : Sq f g M M') (β : Sq f' g' N N') {h : A ⊗ C ⟶ C' ⊗ A'} {k : B ⊗ D ⟶ D' ⊗ B'}
    (w₁ : (f ⊗ₘ f') ≫ (β_ A' C').hom = h) (w₂ : (g ⊗ₘ g') ≫ (β_ B' D').hom = k)
    (w₁' : (β_ A C).hom ≫ (f' ⊗ₘ f) = h) (w₂' : (β_ B D).hom ≫ (g' ⊗ₘ g) = k),
    vcomp (tensorSq α β rfl rfl) (tensorBraiding M' N').hom w₁ w₂ =
      vcomp (tensorBraiding M N).hom (tensorSq β α rfl rfl) w₁' w₂'
  /-- (7): the first hexagon of `D₁`, in the form of Mathlib's `BraidedCategory.hexagon_forward`:
  `a_⊗ then s_{M, N ⊗ P} then a_⊗ = (s_{M,N} ⊗ 1_P) then a_⊗ then (1_N ⊗ s_{M,P})`, squares
  `(M ⊗ N) ⊗ P → N ⊗ (P ⊗ M)` over any boundary `h` presented on the left as
  `((α_ A B C).hom ≫ (β_ A (B ⊗ C)).hom) ≫ (α_ B C A).hom` and on the right as
  `(((β_ A B).hom ⊗ₘ 𝟙 C) ≫ (α_ B A C).hom) ≫ (𝟙 B ⊗ₘ (β_ A C).hom)` (equal by the first hexagon of
  `D₀`). -/
  tensor_hexagon_forward : ∀ {A A' B B' C C' : D₀} (M : Hor A A') (N : Hor B B') (P : Hor C C')
    {h : (A ⊗ B) ⊗ C ⟶ B ⊗ (C ⊗ A)} {k : (A' ⊗ B') ⊗ C' ⟶ B' ⊗ (C' ⊗ A')}
    (w₁ : ((α_ A B C).hom ≫ (β_ A (B ⊗ C)).hom) ≫ (α_ B C A).hom = h)
    (w₂ : ((α_ A' B' C').hom ≫ (β_ A' (B' ⊗ C')).hom) ≫ (α_ B' C' A').hom = k)
    (w₁' : (((β_ A B).hom ⊗ₘ 𝟙 C) ≫ (α_ B A C).hom) ≫ (𝟙 B ⊗ₘ (β_ A C).hom) = h)
    (w₂' : (((β_ A' B').hom ⊗ₘ 𝟙 C') ≫ (α_ B' A' C').hom) ≫ (𝟙 B' ⊗ₘ (β_ A' C').hom) = k),
    vcomp (vcomp (tensorAssociator M N P).hom (tensorBraiding M (tensorHor N P)).hom rfl rfl)
        (tensorAssociator N P M).hom w₁ w₂ =
      vcomp (vcomp (tensorSq (tensorBraiding M N).hom (idSq P) rfl rfl)
          (tensorAssociator N M P).hom rfl rfl)
        (tensorSq (idSq N) (tensorBraiding M P).hom rfl rfl) w₁' w₂'
  /-- (7): the second hexagon of `D₁`, in the form of Mathlib's `BraidedCategory.hexagon_reverse`:
  `a_⊗⁻¹ then s_{M ⊗ N, P} then a_⊗⁻¹ = (1_M ⊗ s_{N,P}) then a_⊗⁻¹ then (s_{M,P} ⊗ 1_N)`, squares
  `M ⊗ (N ⊗ P) → (P ⊗ M) ⊗ N` over any boundary `h` presented on the left as
  `((α_ A B C).inv ≫ (β_ (A ⊗ B) C).hom) ≫ (α_ C A B).inv` and on the right as
  `((𝟙 A ⊗ₘ (β_ B C).hom) ≫ (α_ A C B).inv) ≫ ((β_ A C).hom ⊗ₘ 𝟙 B)` (equal by the second hexagon
  of `D₀`). -/
  tensor_hexagon_reverse : ∀ {A A' B B' C C' : D₀} (M : Hor A A') (N : Hor B B') (P : Hor C C')
    {h : A ⊗ (B ⊗ C) ⟶ (C ⊗ A) ⊗ B} {k : A' ⊗ (B' ⊗ C') ⟶ (C' ⊗ A') ⊗ B'}
    (w₁ : ((α_ A B C).inv ≫ (β_ (A ⊗ B) C).hom) ≫ (α_ C A B).inv = h)
    (w₂ : ((α_ A' B' C').inv ≫ (β_ (A' ⊗ B') C').hom) ≫ (α_ C' A' B').inv = k)
    (w₁' : ((𝟙 A ⊗ₘ (β_ B C).hom) ≫ (α_ A C B).inv) ≫ ((β_ A C).hom ⊗ₘ 𝟙 B) = h)
    (w₂' : ((𝟙 A' ⊗ₘ (β_ B' C').hom) ≫ (α_ A' C' B').inv) ≫ ((β_ A' C').hom ⊗ₘ 𝟙 B') = k),
    vcomp (vcomp (tensorAssociator M N P).inv (tensorBraiding (tensorHor M N) P).hom rfl rfl)
        (tensorAssociator P M N).inv w₁ w₂ =
      vcomp (vcomp (tensorSq (idSq M) (tensorBraiding N P).hom rfl rfl)
          (tensorAssociator M P N).inv rfl rfl)
        (tensorSq (tensorBraiding M P).hom (idSq N) rfl rfl) w₁' w₂'
  /-- (10): `D₁` is symmetric (lines 493-495): `s_{M,N} then s_{N,M} = 1_{M ⊗ N}`, over the boundary
  `(𝟙 (A ⊗ C), 𝟙 (B ⊗ D))` presented by the symmetry of `D₀`. -/
  tensor_symmetry : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor C D),
    vcomp (tensorBraiding M N).hom (tensorBraiding N M).hom
        (SymmetricCategory.symmetry A C) (SymmetricCategory.symmetry B D) =
      idSq (tensorHor M N)
  /-- (9a), the first diagram of item (9) (lines 478-483), (T1) for the braiding as a transformation
  `⊗ ⇒ ⊗ ∘ τ`: `x then s_{M₁ ⊙ M₂, N₁ ⊙ N₂} = (s_{M₁,N₁} ⊙ s_{M₂,N₂}) then x`, squares
  `(M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) → (N₁ ⊙ N₂) ⊗ (M₁ ⊙ M₂)` over `((β_ A₁ B₁).hom, (β_ A₃ B₃).hom)`; Shulman's
  square read with `x` in the direction of item (4), as the node says. -/
  tensorBraiding_interchange : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : D₀} (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂)
    (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃),
    vcomp (interchange M₁ N₁ M₂ N₂).hom (tensorBraiding (hcomp M₁ M₂) (hcomp N₁ N₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorBraiding M₁ N₁).hom (tensorBraiding M₂ N₂).hom)
        (interchange N₁ M₁ N₂ M₂).hom (Category.comp_id _) (Category.comp_id _)
  /-- (9b), the second diagram of item (9) (lines 484-489), (T2) for the braiding:
  `u_{A,B} then s_{U_A,U_B} = U_{β_ A B} then u_{B,A}`, squares `U_{A ⊗ B} → U_B ⊗ U_A` over
  `((β_ A B).hom, (β_ A B).hom)`, with `u` in the direction of item (4). -/
  tensorBraiding_unitInterchange : ∀ (A B : D₀),
    vcomp (unitInterchange A B).hom (tensorBraiding (unit A) (unit B)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (β_ A B).hom) (unitInterchange B A).hom
        (Category.comp_id _) (Category.comp_id _)

end Cattrace
