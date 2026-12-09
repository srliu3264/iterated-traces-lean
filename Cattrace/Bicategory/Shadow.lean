import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Shadows on a bicategory

A *shadow* on a bicategory `B` valued in a category `T` (Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, Definition 2.12, `defn_shadow`,
`literature/iterated_traces-src/iterated_traces.tex` lines 310-330; first defined in Ponto's thesis,
and in Ponto–Shulman, *Shadows and traces in bicategories*, Definition `def:shadow`,
`literature/ponto-shulman-shadows-traces-bicategories/src/traces_bicat.tex` line 1111) consists of

* a functor `⟨−⟩ : B(R, R) → T` for every 0-cell `R` of `B`;
* an isomorphism `θ = θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩` for all 0-cells `R, S` and 1-cells
  `M ∈ B(R, S)`, `N ∈ B(S, R)`, natural in `M` and in `N`;

such that the two diagrams of Definition 2.12 commute: the hexagon (axiom (i), the first diagram)
relating `θ` to the associator `a` of `B`, and the two triangles (axiom (ii), the second diagram)
relating `θ` to the unitors `l`, `r` of `B`.

The paper's notation is translated as in the DAG node `mathlib_bicategory`: `B(R, S)` is `R ⟶ S`,
`M ⊙ N` (first `M`, then `N`) is `M ≫ N`, the unit 1-cell `U_R` is `𝟙 R`, the associator `a` is `α_`,
the unitors `l` and `r` are `λ_` and `ρ_`, and whiskering `f ⊙ N`, `M ⊙ g` is `f ▷ N`, `M ◁ g`.

## Main definitions

* `Cattrace.ShadowStructure sh`: a shadow structure on a given family of functors
  `sh : ∀ R : B, (R ⟶ R) ⥤ T`: the isomorphisms `θ`, their naturality and the two axioms. This is
  the primary notion, so that it can be attached to functors that already exist, as an umbra
  (Definition 5.3) attaches it to two of the four functors of a penumbra.
* `Cattrace.Shadow B T`: a shadow on `B` valued in `T`, bundling the family of functors with its
  shadow structure.

## Implementation notes

Naturality of `θ` is recorded in each variable separately (`θ_naturality_left` in `M`,
`θ_naturality_right` in `N`), as Mathlib records the naturality of a braiding
(`CategoryTheory.BraidedCategory.braiding_naturality_left/right`); joint naturality in `(M, N)`
follows from the two by the exchange law of whiskerings. The axioms are stated with the associator and
unitor 2-cells placed where the typing requires, as the paper's "whenever they make sense".

The hexagon is not the hexagon of a braided monoidal category (Ponto–Shulman, Remark
`thm:not-braiding`): it is a cyclic condition. The braiding of a *symmetric* monoidal category does
satisfy it, so the identity functors with `θ = β_` form a shadow on the one-object bicategory
`CategoryTheory.MonoidalSingleObj C` of a symmetric monoidal category `C`.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]

/-- A shadow structure on a family of functors `sh R = ⟨−⟩ : B(R, R) → T`, one for every 0-cell `R`
of the bicategory `B`, valued in the category `T` (Definition 2.12 of Campbell–Ponto,
`iterated_traces.tex` lines 310-330): the isomorphisms `θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩`, natural in `M`
and `N`, satisfying the hexagon (axiom (i)) and the two unit triangles (axiom (ii)). -/
structure ShadowStructure (sh : ∀ R : B, (R ⟶ R) ⥤ T) where
  /-- The shadow isomorphism `θ = θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩` for `M ∈ B(R, S)` and `N ∈ B(S, R)`
  (Definition 2.12, lines 313-315: "a natural isomorphism `θ : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩`"). -/
  θ : ∀ {R S : B} (M : R ⟶ S) (N : S ⟶ R), (sh R).obj (M ≫ N) ≅ (sh S).obj (N ≫ M)
  /-- Naturality of `θ` in `M`: for a 2-cell `f : M → M'` in `B(R, S)` and `N ∈ B(S, R)`,
  `⟨f ⊙ N⟩ ; θ_{M',N} = θ_{M,N} ; ⟨N ⊙ f⟩` (Definition 2.12, lines 313-315, "natural"). -/
  θ_naturality_left : ∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
    (sh R).map (f ▷ N) ≫ (θ M' N).hom = (θ M N).hom ≫ (sh S).map (N ◁ f) := by cat_disch
  /-- Naturality of `θ` in `N`: for `M ∈ B(R, S)` and a 2-cell `g : N → N'` in `B(S, R)`,
  `⟨M ⊙ g⟩ ; θ_{M,N'} = θ_{M,N} ; ⟨g ⊙ M⟩` (Definition 2.12, lines 313-315, "natural"). -/
  θ_naturality_right : ∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
    (sh R).map (M ◁ g) ≫ (θ M N').hom = (θ M N).hom ≫ (sh S).map (g ▷ M) := by cat_disch
  /-- Axiom (i), the first diagram of Definition 2.12 (lines 316-323), the hexagon: for
  `M ∈ B(R, S)`, `N ∈ B(S, T')`, `P ∈ B(T', R)`, the two composites
  `⟨(M ⊙ N) ⊙ P⟩ --θ_{M ⊙ N, P}--> ⟨P ⊙ (M ⊙ N)⟩ --⟨a⟩--> ⟨(P ⊙ M) ⊙ N⟩` and
  `⟨(M ⊙ N) ⊙ P⟩ --⟨a⟩--> ⟨M ⊙ (N ⊙ P)⟩ --θ_{M, N ⊙ P}--> ⟨(N ⊙ P) ⊙ M⟩ --⟨a⟩--> ⟨N ⊙ (P ⊙ M)⟩
  --θ_{N, P ⊙ M}--> ⟨(P ⊙ M) ⊙ N⟩` agree, where `a` is the associator of `B` in the direction the
  typing requires (its inverse in the first composite). -/
  θ_hexagon : ∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
    (θ (M ≫ N) P).hom ≫ (sh T').map (α_ P M N).inv =
      (sh R).map (α_ M N P).hom ≫ (θ M (N ≫ P)).hom ≫ (sh S).map (α_ N P M).hom ≫
        (θ N (P ≫ M)).hom := by cat_disch
  /-- Axiom (ii), the left triangle of the second diagram of Definition 2.12 (lines 324-329): for
  `M ∈ B(C, C)`, `θ_{M, U_C} ; ⟨l⟩ = ⟨r⟩ : ⟨M ⊙ U_C⟩ → ⟨M⟩`, with `l : U_C ⊙ M → M` and
  `r : M ⊙ U_C → M` the unitors of `B`. -/
  θ_leftUnitor : ∀ {C : B} (M : C ⟶ C),
    (θ M (𝟙 C)).hom ≫ (sh C).map (λ_ M).hom = (sh C).map (ρ_ M).hom := by cat_disch
  /-- Axiom (ii), the right triangle of the second diagram of Definition 2.12 (lines 324-329): for
  `M ∈ B(C, C)`, `θ_{U_C, M} ; ⟨r⟩ = ⟨l⟩ : ⟨U_C ⊙ M⟩ → ⟨M⟩`, with `l : U_C ⊙ M → M` and
  `r : M ⊙ U_C → M` the unitors of `B`. -/
  θ_rightUnitor : ∀ {C : B} (M : C ⟶ C),
    (θ (𝟙 C) M).hom ≫ (sh C).map (ρ_ M).hom = (sh C).map (λ_ M).hom := by cat_disch

attribute [reassoc (attr := simp)] ShadowStructure.θ_naturality_left
  ShadowStructure.θ_naturality_right
attribute [reassoc] ShadowStructure.θ_hexagon ShadowStructure.θ_leftUnitor
  ShadowStructure.θ_rightUnitor

/-- A shadow on the bicategory `B` valued in the category `T` (Definition 2.12 of Campbell–Ponto,
`iterated_traces.tex` lines 310-330): functors `⟨−⟩ : B(R, R) → T` for every 0-cell `R` of `B`,
with a shadow structure `θ` on them (`Cattrace.ShadowStructure`). -/
structure Shadow (B : Type u) [Bicategory.{w, v} B] (T : Type u') [Category.{v'} T] where
  /-- The functors `⟨−⟩ : B(R, R) → T`, one for every 0-cell `R` of `B` (Definition 2.12,
  lines 311-313). -/
  sh : ∀ R : B, (R ⟶ R) ⥤ T
  /-- The shadow isomorphisms `θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩` with their naturality and the axioms
  (i) and (ii) of Definition 2.12. -/
  str : ShadowStructure sh

end Cattrace
