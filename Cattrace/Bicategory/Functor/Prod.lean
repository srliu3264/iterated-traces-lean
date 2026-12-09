import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The product of two pseudofunctors

DAG node `def_pseudofunctor_prod`. For pseudofunctors `F : A ⥤ᵖ A'` and `G : B ⥤ᵖ B'` between
bicategories, their product `F.prod G : A × B ⥤ᵖ A' × B'` is the pseudofunctor between the product
bicategories (`CategoryTheory.Bicategory.prod`, Mathlib/CategoryTheory/Bicategory/Product.lean) that
acts componentwise: `(X, Y) ↦ (F X, G Y)` on 0-cells, `(f, g) ↦ (F f, G g)` on 1-cells,
`(α, β) ↦ (F α, G β)` on 2-cells, with unit constraint `(F_X, G_Y) : (F U_X, G U_Y) ≅ (U_{F X}, U_{G Y})`
and composition constraint `(F_{f,f'}, G_{g,g'}) : (F (f ⊙ f'), G (g ⊙ g')) ≅ (F f ⊙ F f', G g ⊙ G g')`.
The pseudofunctor axioms hold because they hold in each component and the structure of the product
bicategory is componentwise.

## Source

The product of pseudofunctors is used without being defined by Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems* (Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex`
lines 963-983: the tensor product `⊗ : B × B → B` of a monoidal bicategory and its associator), by Stay,
*Compact closed bicategories* (`literature/stay-compact-closed-bicategories/src/ccb.tex` lines 694-696:
"(A B) C as a shorthand for functors like ⊗ ∘ (⊗ × 1) : C³ → C") and by Johnson–Yau, *2-Dimensional
Categories* (`literature/johnson-yau-2-dimensional-categories/src/monoidal_bicat.tex` lines 66-89, the
associator between `⊗(⊗ × 1)` and `⊗(1 × ⊗)`; `tricat.tex` lines 456-473 and 524-533, `⊗ × 1 × 1`,
`1 × ⊗ × 1`, `1 × 1 × ⊗`). With `CategoryTheory.Pseudofunctor.id` and `CategoryTheory.Pseudofunctor.comp`
it gives the pseudofunctors `⊗ ∘ (⊗ × 1)`, `⊗ ∘ (1 × ⊗) : B³ → B`, `⊗ × 1 × 1`, `1 × ⊗ × 1`,
`1 × 1 × ⊗ : B⁴ → B³` and `1 × (I ⊗ −)` of the definition of a monoidal bicategory
(DAG node `def_monoidal_bicategory`).

## Translation

The paper's `B(X, Y)` is `X ⟶ Y`, `f ⊙ f'` ("`f` then `f'`") is `f ≫ f'`, `U_X` is `𝟙 X`; a 1-cell
`(X, Y) ⟶ (X', Y')` of the product bicategory is a pair `(f, g) = f ×ₘ g` of 1-cells, a 2-cell a pair
of 2-cells, and composition, whiskering, the associator and the unitors of the product are componentwise
(`CategoryTheory.Bicategory.prod`). A pseudofunctor's unit constraint `F.mapId X : F.map (𝟙 X) ≅ 𝟙 (F.obj X)`
and composition constraint `F.mapComp f f' : F.map (f ≫ f') ≅ F.map f ≫ F.map f'` are Mathlib's
directions, inverse to Stay's "tensorator" `(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')`.

Mathlib (v4.35.0) has the product of functors of categories (`CategoryTheory.Functor.prod`) and, for
bicategories, the projections, sections and swap of a product (`Bicategory.Prod.fst`, `snd`, `sectL`,
`sectR`, `swap`), but no product of pseudofunctors (checked 2026-10-25 with `rg` over
`Mathlib/CategoryTheory/Bicategory/`).
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Pseudofunctor

open Bicategory CategoryTheory.Prod

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {A' : Type u₂} [Bicategory.{w₂, v₂} A']
variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {B' : Type u₄} [Bicategory.{w₄, v₄} B']

/-- The product `F × G : A × B ⥤ᵖ A' × B'` of two pseudofunctors `F : A ⥤ᵖ A'` and `G : B ⥤ᵖ B'`
between bicategories (DAG node `def_pseudofunctor_prod`; Stay, `ccb.tex` lines 694-696; Johnson–Yau,
`monoidal_bicat.tex` lines 66-89). It acts componentwise on 0-cells, 1-cells and 2-cells, its unit
and composition constraints are the pairs of those of `F` and `G`, and its axioms hold componentwise
because the structure of the product bicategory `CategoryTheory.Bicategory.prod` is componentwise. -/
def prod (F : A ⥤ᵖ A') (G : B ⥤ᵖ B') : (A × B) ⥤ᵖ (A' × B') where
  obj X := (F.obj X.1, G.obj X.2)
  map f := F.map f.1 ×ₘ G.map f.2
  map₂ η := F.map₂ η.1 ×ₘ G.map₂ η.2
  map₂_id f := Prod.ext (F.map₂_id f.1) (G.map₂_id f.2)
  map₂_comp η θ := Prod.ext (F.map₂_comp η.1 θ.1) (G.map₂_comp η.2 θ.2)
  mapId X := Iso.prod (F.mapId X.1) (G.mapId X.2)
  mapComp f g := Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)
  -- the binders of this field are `(f) {g h} (η)`: the two implicit ones are bound positionally
  map₂_whisker_left f _ _ η :=
    Prod.ext (F.map₂_whisker_left f.1 η.1) (G.map₂_whisker_left f.2 η.2)
  map₂_whisker_right η h :=
    Prod.ext (F.map₂_whisker_right η.1 h.1) (G.map₂_whisker_right η.2 h.2)
  map₂_associator f g h :=
    Prod.ext (F.map₂_associator f.1 g.1 h.1) (G.map₂_associator f.2 g.2 h.2)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f.1) (G.map₂_left_unitor f.2)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f.1) (G.map₂_right_unitor f.2)

variable (F : A ⥤ᵖ A') (G : B ⥤ᵖ B')

/-- The product pseudofunctor on 0-cells: `(X, Y) ↦ (F X, G Y)`. -/
@[simp] lemma prod_obj (X : A × B) : (F.prod G).obj X = (F.obj X.1, G.obj X.2) := rfl

/-- The product pseudofunctor on 1-cells: `(f, g) ↦ (F f, G g)`. -/
@[simp] lemma prod_map {X Y : A × B} (f : X ⟶ Y) : (F.prod G).map f = F.map f.1 ×ₘ G.map f.2 := rfl

/-- The product pseudofunctor on 2-cells: `(α, β) ↦ (F α, G β)`. -/
@[simp] lemma prod_map₂ {X Y : A × B} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.prod G).map₂ η = F.map₂ η.1 ×ₘ G.map₂ η.2 := rfl

/-- The unit constraint of the product pseudofunctor is the pair of the unit constraints. -/
@[simp] lemma prod_mapId (X : A × B) :
    (F.prod G).mapId X = Iso.prod (F.mapId X.1) (G.mapId X.2) := rfl

/-- The composition constraint of the product pseudofunctor is the pair of the composition
constraints. -/
@[simp] lemma prod_mapComp {X Y Z : A × B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.prod G).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2) := rfl

end CategoryTheory.Pseudofunctor
