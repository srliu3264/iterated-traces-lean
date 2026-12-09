import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Cattrace.Bicategory.Functor.Prod

/-!
# The product of two pseudonatural transformations

DAG node `def_pseudonatural_transformation_prod`. For pseudonatural (strong) transformations
`σ : F ⇒ F'` between pseudofunctors `F, F' : A ⥤ᵖ A'` and `τ : G ⇒ G'` between `G, G' : B ⥤ᵖ B'`,
their product `σ.prod τ : F.prod G ⇒ F'.prod G'` is the pseudonatural transformation between the
product pseudofunctors (`CategoryTheory.Pseudofunctor.prod`, `Cattrace.Bicategory.Functor.Prod`)
with components `(σ_X, τ_Y) : (F X, G Y) → (F' X, G' Y)` and naturality 2-cells `(σ_f, τ_g)`.
Its axioms hold because they hold in each component and the structure of the product bicategory
`CategoryTheory.Bicategory.prod` is componentwise.

## Source

The product of pseudonatural transformations is used without being defined by Campbell–Ponto,
*Iterated traces in 2-categories and Lefschetz theorems* (Definition 6.3,
`literature/iterated_traces-src/iterated_traces.tex` lines 963-983, through the pentagonator and the
2-unitors of a monoidal bicategory), by Stay, *Compact closed bicategories*
(`literature/stay-compact-closed-bicategories/src/ccb.tex` lines 703-720, the edges `a D` and `A a` of
the pentagonator, and lines 841-875, the edges `l B`, `r B`, `A l`, `A r` of the 2-unitors) and by
Johnson–Yau, *2-Dimensional Categories* (`literature/johnson-yau-2-dimensional-categories/src/tricat.tex`
lines 524-525, `⊗ ⋆ (a × 1)` and `⊗ ⋆ (1 × a)`, and lines 566-568, `⊗ ⋆ (ℓ × 1)`, `⊗ ⋆ (1 × ℓ)`,
`⊗ ⋆ (r^• × 1)`, `⊗ ⋆ (1 × r^•)`). With the identity transformation `1_{1_B}` of the identity
pseudofunctor it gives `a × 1_{1_B}` and `1_{1_B} × a`, whose post-whiskerings by `⊗`
(DAG node `def_pseudonatural_transformation_whisker`) are the pseudonatural transformations
`(A, B, C, D) ↦ a_{A,B,C} ⊗ U_D` and `(A, B, C, D) ↦ U_A ⊗ a_{B,C,D}` in the source of the pentagonator,
and `L × 1_{1_B}`, `R × 1_{1_B}`, `1_{1_B} × L`, `1_{1_B} × R` in the 2-unitors
(DAG node `def_monoidal_bicategory`).

## Translation

A pseudonatural transformation is Mathlib's `CategoryTheory.Pseudofunctor.StrongTrans`
(Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Pseudo.lean): components `app X` and
naturality 2-isomorphisms `naturality f : F.map f ≫ app Y ≅ app X ≫ G.map f` (Mathlib's direction, the
inverse of Stay's and Leinster's `σ_f`), with the axioms `naturality_naturality`, `naturality_id`,
`naturality_comp`. A 1-cell of the product bicategory is a pair `f ×ₘ g` of 1-cells, a 2-cell a pair of
2-cells, and composition, whiskering, the associator and the unitors of the product are componentwise
(`CategoryTheory.Bicategory.prod`), so every axiom of the product transformation is the pair of the
axioms of its factors (`Prod.ext`).

Mathlib (v4.35.0) has the product of natural transformations of functors of categories
(`CategoryTheory.NatTrans.prod`) but no product of strong transformations of pseudofunctors
(DAG node `def_pseudonatural_transformation_prod`, searches of 2026-10-25).
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory CategoryTheory.Prod

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {A' : Type u₂} [Bicategory.{w₂, v₂} A']
variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {B' : Type u₄} [Bicategory.{w₄, v₄} B']
variable {F F' : A ⥤ᵖ A'} {G G' : B ⥤ᵖ B'}

/-- The product `σ × τ : F × G ⇒ F' × G'` of two pseudonatural transformations `σ : F ⇒ F'` and
`τ : G ⇒ G'` between pseudofunctors of bicategories (DAG node `def_pseudonatural_transformation_prod`;
Stay, `ccb.tex` lines 703-720 and 841-875; Johnson–Yau, `tricat.tex` lines 524-525 and 566-568). Its
components are the pairs `(σ_X, τ_Y)`, its naturality 2-cells the pairs `(σ_f, τ_g)`, and its axioms
hold componentwise because the structure of the product bicategory `CategoryTheory.Bicategory.prod`
is componentwise. -/
def prod (σ : F.StrongTrans F') (τ : G.StrongTrans G') :
    (F.prod G).StrongTrans (F'.prod G') where
  app X := σ.app X.1 ×ₘ τ.app X.2
  naturality f := Iso.prod (σ.naturality f.1) (τ.naturality f.2)
  naturality_naturality η :=
    Prod.ext (σ.naturality_naturality η.1) (τ.naturality_naturality η.2)
  naturality_id X := Prod.ext (σ.naturality_id X.1) (τ.naturality_id X.2)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1) (τ.naturality_comp f.2 g.2)

variable (σ : F.StrongTrans F') (τ : G.StrongTrans G')

/-- The component of the product transformation at `(X, Y)` is the pair `(σ_X, τ_Y)`. -/
@[simp] lemma prod_app (X : A × B) : (σ.prod τ).app X = σ.app X.1 ×ₘ τ.app X.2 := rfl

/-- The naturality 2-cell of the product transformation at `(f, g)` is the pair `(σ_f, τ_g)`. -/
@[simp] lemma prod_naturality {X Y : A × B} (f : X ⟶ Y) :
    (σ.prod τ).naturality f = Iso.prod (σ.naturality f.1) (τ.naturality f.2) := rfl

end CategoryTheory.Pseudofunctor.StrongTrans
