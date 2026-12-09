import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Pseudonatural adjoint equivalences

A *pseudonatural adjoint equivalence* `σ : F ⇒ G` between pseudofunctors `F, G : J → C` is an adjoint
equivalence from `F` to `G` in the bicategory `Bicat_ps(J, C)` of pseudofunctors, pseudonatural
(strong) transformations and modifications: pseudonatural transformations `σ : F ⇒ G` and
`σ^• : G ⇒ F` with invertible modifications `η : 1_F ⇛ σ ⊙ σ^•` and `ε : σ^• ⊙ σ ⇛ 1_G` satisfying
the triangle identity. Its component at a 0-cell `X` of `J` is an adjoint equivalence
`(σ_X, σ^•_X, η_X, ε_X)` in `C`.

This is the notion in Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
Definition 6.3 (`literature/iterated_traces-src/iterated_traces.tex`, line 969: "an adjoint
equivalence `a : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` that is pseudonatural in `A, B, C`"; line 978: "adjoint
equivalence 1-cells `L_A : I ⊗ A → A` and `R_A : A ⊗ I → A` that are pseudonatural in `A`"), after
Stay, *Compact closed bicategories* (`literature/stay-compact-closed-bicategories/src/ccb.tex`,
lines 624-631: equivalence, adjoint equivalence, the adjoint inverse `f^•`; lines 700-702 and
838-840: the associator and unitors), in the reading of Johnson–Yau, *2-Dimensional Categories*
(`literature/johnson-yau-2-dimensional-categories/src/tricat.tex`, Definition `def:tricategory`,
lines 448-481 and 482-520: "an adjoint equivalence `(a, a^•, η_a, ε_a)` in the bicategory
`Bicat_ps(T^3, T)`"; `adjunctions.tex`, Definition `definition:internal-equivalence`, lines 1019-1028).
The paper's `L_A⁻¹`, `R_A⁻¹` in Definition 6.4 are the components `L^•_A`, `R^•_A` of the adjoint
inverses.

In Lean, `Bicat_ps(J, C)` is `Pseudofunctor J C` with the scoped instance
`CategoryTheory.Pseudofunctor.StrongTrans.instBicategory` (opened in this file), whose 1-cells are
`CategoryTheory.Pseudofunctor.StrongTrans` and whose 2-cells are modifications
(`StrongTrans.Hom`, with the modification `as`); an adjoint equivalence in a bicategory is
`CategoryTheory.Bicategory.Equivalence`. So the notion is `Bicategory.Equivalence F G` in that
bicategory (`Cattrace.Pseudofunctor.AdjEquiv F G`, an abbreviation), and nothing is defined anew; this
module names it and gives its components.

## Main definitions

* `Cattrace.Pseudofunctor.AdjEquiv F G`: pseudonatural adjoint equivalences from `F` to `G`,
  `Bicategory.Equivalence F G` in `Pseudofunctor J C`. For `e : AdjEquiv F G`, `e.hom`, `e.inv` are
  `σ`, `σ^•`, `e.unit`, `e.counit` the invertible modifications `η`, `ε`, `e.left_triangle` the
  triangle identity.
* `Cattrace.Pseudofunctor.AdjEquiv.homApp e X`, `invApp e X`: the component 1-cells `σ_X`, `σ^•_X`.
* `Cattrace.Pseudofunctor.AdjEquiv.unitApp e X`, `counitApp e X`: the component 2-cells `η_X`, `ε_X`,
  as isomorphisms `𝟙 (F.obj X) ≅ σ_X ≫ σ^•_X` and `σ^•_X ≫ σ_X ≅ 𝟙 (G.obj X)`.
* `Cattrace.Pseudofunctor.AdjEquiv.app e X`: the component adjoint equivalence
  `(σ_X, σ^•_X, η_X, ε_X)` of `C` (Johnson–Yau, Example `example:equiv-in-bicatpsAB`).
* `Cattrace.Pseudofunctor.isoApp Γ X`: the component `Γ_X` of an invertible modification `Γ`, as an
  isomorphism of 2-cells; used for `unitApp` and `counitApp`.

## Conventions

Composition is diagrammatic, as in the DAG nodes `mathlib_bicategory` and
`mathlib_pseudofunctor_bicategory`: `σ ⊙ σ^•` (first `σ`, then `σ^•`) is `σ ≫ σ^•`, with components
`σ_X ≫ σ^•_X`; the unit `1_F` is `𝟙 F`, with components `𝟙 (F.obj X)`. The other reading of Stay's
phrase, a pseudonatural transformation each of whose components is an adjoint equivalence 1-cell,
gives the same notion up to the choice of the adjoint inverses (Johnson–Yau, Proposition
`proposition:adjoint-equivalence-componentwise`, `adjunctions.tex` lines 1312-1336); the DAG node
`def_pseudonatural_adjoint_equivalence` takes the reading above, so that `σ^•`, `η`, `ε` are data.

`AdjEquiv` is an abbreviation, so a variable or structure field `e : AdjEquiv F G` has `e.hom`,
`e.unit`, ... from `Bicategory.Equivalence` and `e.homApp X`, `e.app X`, ... from this module, both
by dot notation. For a term whose inferred type is displayed as `F ≌ G`, such as
`Bicategory.Equivalence.id F`, Lean looks up dot notation under `Bicategory.Equivalence` only; write
`AdjEquiv.homApp e X` there.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The component `Γ_X : η_X ≅ θ_X` of an invertible modification `Γ : η ≅ θ` between pseudonatural
transformations `η, θ : F ⇒ G`, as an isomorphism of 2-cells of `C`: the components of an invertible
modification are invertible (Johnson–Yau, Lemma `invertible-modification`, `functors.tex` line 1425;
the DAG node `mathlib_invertible_modification`). `Γ.hom.as` is the modification, `Γ.inv.as` its inverse, and
their components compose to identities because `Γ.hom ≫ Γ.inv = 𝟙` and `Γ.inv ≫ Γ.hom = 𝟙` hold
componentwise by definition of the vertical composition of modifications. -/
@[simps]
def isoApp {F G : CategoryTheory.Pseudofunctor J C} {η θ : F ⟶ G} (Γ : η ≅ θ) (X : J) :
    η.app X ≅ θ.app X where
  hom := Γ.hom.as.app X
  inv := Γ.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) Γ.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) Γ.inv_hom_id

/-- A pseudonatural adjoint equivalence from `F` to `G` (Campbell–Ponto, Definition 6.3, lines 969 and
978: "an adjoint equivalence ... that is pseudonatural in ..."; Stay, `ccb.tex` lines 624-631,
700-702, 838-840; Johnson–Yau, `tricat.tex` lines 448-520): an adjoint equivalence
`(σ, σ^•, η, ε)` from `F` to `G` in the bicategory `Bicat_ps(J, C)` of pseudofunctors, i.e.
`CategoryTheory.Bicategory.Equivalence F G` for the scoped bicategory instance
`CategoryTheory.Pseudofunctor.StrongTrans.instBicategory` on `Pseudofunctor J C`. For
`e : AdjEquiv F G`: `e.hom : F ⟶ G` and `e.inv : G ⟶ F` are the pseudonatural transformations `σ`
and `σ^•` (`CategoryTheory.Pseudofunctor.StrongTrans`), `e.unit : 𝟙 F ≅ e.hom ≫ e.inv` and
`e.counit : e.inv ≫ e.hom ≅ 𝟙 G` the invertible modifications `η : 1_F ⇛ σ ⊙ σ^•` and
`ε : σ^• ⊙ σ ⇛ 1_G`, and `e.left_triangle` the triangle identity (the other one follows,
`Bicategory.Equivalence.right_triangle`). -/
abbrev AdjEquiv (F G : CategoryTheory.Pseudofunctor J C) : Type _ :=
  Bicategory.Equivalence F G

namespace AdjEquiv

variable {F G : CategoryTheory.Pseudofunctor J C} (e : AdjEquiv F G) (X : J)

/-- The component 1-cell `σ_X : F X → G X` of the pseudonatural adjoint equivalence `(σ, σ^•, η, ε)`
at the 0-cell `X` (the paper's `a_{A,B,C}`, `L_A`, `R_A` of Definition 6.3). -/
abbrev homApp : F.obj X ⟶ G.obj X :=
  e.hom.app X

/-- The component 1-cell `σ^•_X : G X → F X` of the adjoint inverse at the 0-cell `X` (the paper's
`L_A⁻¹`, `R_A⁻¹` of Definition 6.4, line 988; Stay's `f^•`, `ccb.tex` line 631). -/
abbrev invApp : G.obj X ⟶ F.obj X :=
  e.inv.app X

/-- The component `η_X : 𝟙 (F X) ≅ σ_X ≫ σ^•_X` of the unit `η : 1_F ⇛ σ ⊙ σ^•` at the 0-cell `X`,
an invertible 2-cell of `C`. -/
abbrev unitApp : 𝟙 (F.obj X) ≅ e.homApp X ≫ e.invApp X :=
  isoApp e.unit X

/-- The component `ε_X : σ^•_X ≫ σ_X ≅ 𝟙 (G X)` of the counit `ε : σ^• ⊙ σ ⇛ 1_G` at the 0-cell `X`,
an invertible 2-cell of `C`. -/
abbrev counitApp : e.invApp X ≫ e.homApp X ≅ 𝟙 (G.obj X) :=
  isoApp e.counit X

/-- The component at the 0-cell `X` of a pseudonatural adjoint equivalence `(σ, σ^•, η, ε)` is the
adjoint equivalence `(σ_X, σ^•_X, η_X, ε_X)` of `C` (Johnson–Yau, Example
`example:equiv-in-bicatpsAB`, `adjunctions.tex` lines 1133-1145: "for each object `X` we have adjoint
equivalences `φ_X : FX → GX` and `φ^•_X : GX → FX`"): the triangle identity of `e` holds
componentwise, since the whiskerings, the associator and the unitors of `Bicat_ps(J, C)` are those
of `C` componentwise. So each `σ_X` is an adjoint equivalence 1-cell with chosen adjoint inverse
`σ^•_X`, as Definition 6.4 of the paper uses `L_A`, `R_A`. -/
@[simps]
def app : F.obj X ≌ G.obj X where
  hom := e.homApp X
  inv := e.invApp X
  unit := e.unitApp X
  counit := e.counitApp X
  left_triangle := by
    ext
    -- The triangle identity of `e` in `Bicat_ps(J, C)`, read at the component `X`: the whiskerings,
    -- the associator and the unitors of `Bicat_ps(J, C)` are those of `C` componentwise.
    have h := congrArg (fun m => m.as.app X) e.left_triangle_hom
    simp [leftZigzag, bicategoricalComp] at h ⊢
    exact h

end AdjEquiv

end Cattrace.Pseudofunctor
