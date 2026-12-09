import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.StrongTransWhisker

/-!
# Transport of pseudonatural transformations and adjoint equivalences along equalities of pseudofunctors

DAG node `def_pseudonatural_adjoint_equivalence_transport` (a Lean device, not a result of the literature; the
pre-whiskering is Johnson–Yau, `literature/johnson-yau-2-dimensional-categories/src/tricat.tex`, Definition
`def:transformation-tensor` with `Γ = 1`, lines 1583-1656, in the pseudo case, as `Cattrace.Bicategory.StrongTransWhisker`
and `StrongTransWhiskerModification` already realise it for transformations and modifications). Designed by G4's
preparation of `shulman_symmetric_5_1` (`lean/.sandbox/G4/shulman_symmetric_5_1/DESIGN.md` §3.1-3.2), made a module and a
node of its own on the request of G1's class owner (2026-11-13), placed upstream of `Cattrace.Bicategory.Monoidal.Struct`
and never under `Weak/`; stated and compiled 2026-11-13.

Let `J, J', C` be bicategories, `P, P', Q, Q' : J ⥤ᵖ C` pseudofunctors with `hP : P = P'`, `hQ : Q = Q'`, and `K : J' ⥤ᵖ J`.
In the bicategory of pseudofunctors `Bicat_ps(J, C)` (Mathlib's scoped `Pseudofunctor.StrongTrans.instBicategory`):

* `Cattrace.Pseudofunctor.StrongTrans.transport hP hQ σ a n ha hn : P' ⟶ Q'`, for a strong transformation `σ : P ⟶ Q`
  and **explicitly given** components `a : ∀ X, P'.obj X ⟶ Q'.obj X` and naturality cells `n`, which are required (`HEq`,
  the types differing only through `hP`, `hQ`) to be those of `σ`. Its components and cells are `a` and `n`
  **definitionally** (`transport_app`, `transport_naturality`); its three axioms are those of `σ`, by `subst`.
* `Cattrace.Pseudofunctor.AdjEquiv.precomp K e : AdjEquiv (K.comp P) (K.comp Q)`, the pre-whiskering of a pseudonatural
  adjoint equivalence `e : P ≃ Q` (`Cattrace.Pseudofunctor.AdjEquiv`, node `def_pseudonatural_adjoint_equivalence`): hom and
  inv the pre-whiskered transformations `StrongTrans.precomp` (components `e.hom.app (K.obj X)`, cells
  `e.hom.naturality (K.map f)`, on the nose), unit and counit the modifications with components `e.unitApp (K.obj X)`,
  `e.counitApp (K.obj X)`, triangle identity componentwise at `K.obj X`.
* `Cattrace.Pseudofunctor.AdjEquiv.transport hP hQ e a n ha hn a' n' ha' hn' u hu c hc : AdjEquiv P' Q'`, the transport of a
  pseudonatural adjoint equivalence, with the components and cells of `hom`, `inv` and the components of the unit and
  counit given explicitly and required (`HEq`) to be those of `e`; every datum of the result is definitionally the given
  one (`transport_homApp`, `transport_invApp`, `transport_unitApp`, `transport_counitApp`), the axioms are `e`'s by `subst`.

## Why, and the relation to `AdjEquiv.castId`

The user is `shulman_symmetric_5_1` (`Cattrace.DoubleCategory.ShulmanSymmetric`): the classes `Cattrace.MonoidalBicategoryStruct`
and `BraidedMonoidalBicategoryStructWeak` fix the endpoints of their adjoint equivalences as pseudofunctors built with
Mathlib's `Pseudofunctor.comp`/`prod` (`assocSource B tensor`, …), while the hats of Shulman's Theorem 4.6
(`Cattrace.DoubleCategory.Hat`) are typed between `Horizontal.map F` and `Horizontal.map G` on another index bicategory; the
two agree on 0-cells and 1-cells by `rfl` and are equal as pseudofunctors (`Horizontal.map_comp`, `map_prod` are
propositional). `precomp` reindexes, `transport` moves the hat across the equality while keeping its components
`â_{X,Y,Z}` **definitionally** the components of the class field — which no transport by `cast`/`▸` (stuck terms) or by
composition with `Cattrace.Pseudofunctor.AdjEquiv.castId` (`Cattrace.Bicategory.Monoidal.Struct` l. 98: components
`eqToHom (obj_congr h X)`, so the composite `castId hP.symm ≫ e ≫ castId hQ` has components `𝟙 ≫ â ≫ 𝟙`, `castId_homApp`)
achieves. **Route chosen: `subst`, not `castId`**, for that reason and so that this module imports neither `Struct` nor
anything under `Monoidal/` (it sits upstream of `Struct`, which imports its two imports). The relation to `castId`:
`AdjEquiv.transport hP hQ e …` and `castId hP.symm ≫ e ≫ castId hQ` agree on every component up to the unitors of
`Bicat_ps(J, C)` — `castId_homApp`, `castId_invApp` (and, under `[Bicategory.Strict C]`, `castId_unitApp_hom`,
`castId_counitApp_hom`, `castId_hom_naturality_hom`) are the reference normal forms of the `eqToHom` route, `transport_homApp`,
…, of this one; the equality of the two equivalences is not stated here (not needed by the user).

## LEAN SHAPE (verified by the compile of 2026-11-13; the `HEq.rfl` closures at the use sites are not)

The proofs are `subst hP hQ; obtain rfl : a = σ.app := eq_of_heq ha; …; exact σ.naturality_id` and, for the adjoint
equivalence, `exact e.unit.hom.as.naturality f` and `exact e.left_triangle` after the substitutions: they rely on the
eta rule for structures (`{app := e.hom.app, naturality := fun f => e.hom.naturality f, …}` is `e.hom`, `isoMk (unitApp e) _` is
`e.unit`) and on Mathlib's `StrongTrans.vcomp`/`id` having naturality cells given by explicit formulas in the factors'
cells (`NaturalTransformation/Oplax.lean` l. 379-401, `Pseudo.lean` l. 109-120), so that `(precomp σ K ≫ precomp τ K).naturality
f` is `(σ ≫ τ).naturality (K.map f)`. All of this elaborates: `exact e.left_triangle` closes (the eta rule fires), so the
componentwise fallback (the pattern of `Cattrace.Pseudofunctor.AdjEquiv.app`) was not needed. **Not verified here:** at the
use sites the `HEq` hypotheses are meant to be closed by `HEq.rfl` when the two pseudofunctors agree on 0-cells and
1-cells by `rfl`; each use site must test this, the `n` argument first (the naturality-cell family: a lambda over three
binders against a projection under them, where eta for functions and for `Iso` must both fire — G1 S13, 2026-11-13).
When an `HEq.rfl` fails, pass the transformation's own component function (`σ.app`, `fun X Y f => σ.naturality f`) in its
place: the field is then that term, still definitionally the intended one, only displayed differently.

## Conventions

Those of `Cattrace.Bicategory.PseudonaturalAdjointEquivalence`: `AdjEquiv F G` is `Bicategory.Equivalence F G` in
`Pseudofunctor J C` under `open scoped Pseudofunctor.StrongTrans`; `e.hom`, `e.inv` strong transformations, `e.unit`,
`e.counit` invertible modifications (isomorphisms of `StrongTrans.homCategory`), `AdjEquiv.homApp/invApp/unitApp/counitApp`
their components (written with the namespace: `e : AdjEquiv F G` displays as `F ≌ G`, so dot notation looks under
`Bicategory.Equivalence` only). Composition is diagrammatic. The whiskerings are `Cattrace.Pseudofunctor.StrongTrans.precomp`,
`postcomp` (the latter not used here). No `sorry`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {J' : Type u₂} [Bicategory.{w₂, v₂} J']
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

namespace StrongTrans

/-- Transport of a strong transformation `σ : P ⟶ Q` along equalities `P = P'`, `Q = Q'` of pseudofunctors, with the
components `a` and the naturality cells `n` of the result given explicitly (typed over `P'`, `Q'`) and required to be
the ones of `σ` (`HEq`, since the types differ only through the equalities). The components and cells of the result
are `a` and `n` definitionally (`transport_app`, `transport_naturality`); the three axioms are those of `σ`, by `subst`.
Used with `a`, `n` the terms the user wants to see (`â_{X,Y,Z}`, the hat cells), and `ha`, `hn` closed by `HEq.rfl` when
`P`, `P'` agree on 0-cells and 1-cells by `rfl`, which is the case for the endpoint pseudofunctors of
`Cattrace.MonoidalBicategoryStruct` against `Horizontal.map` of the composite double functors. -/
def transport {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (σ : P ⟶ Q)
    (a : ∀ X, P'.obj X ⟶ Q'.obj X)
    (n : ∀ X Y (f : X ⟶ Y), P'.map f ≫ a Y ≅ a X ≫ Q'.map f)
    (ha : HEq a σ.app) (hn : HEq n (fun X Y (f : X ⟶ Y) => σ.naturality f)) : P' ⟶ Q' where
  app := a
  naturality f := n _ _ f
  naturality_naturality := by
    subst hP hQ
    obtain rfl : a = σ.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => σ.naturality f := eq_of_heq hn
    exact σ.naturality_naturality
  naturality_id := by
    subst hP hQ
    obtain rfl : a = σ.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => σ.naturality f := eq_of_heq hn
    exact σ.naturality_id
  naturality_comp := by
    subst hP hQ
    obtain rfl : a = σ.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => σ.naturality f := eq_of_heq hn
    exact σ.naturality_comp

@[simp] theorem transport_app {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (σ : P ⟶ Q)
    (a : ∀ X, P'.obj X ⟶ Q'.obj X) (n : ∀ X Y (f : X ⟶ Y), P'.map f ≫ a Y ≅ a X ≫ Q'.map f)
    (ha : HEq a σ.app) (hn : HEq n (fun X Y (f : X ⟶ Y) => σ.naturality f)) (X : J) :
    (transport hP hQ σ a n ha hn).app X = a X := rfl

theorem transport_naturality {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (σ : P ⟶ Q)
    (a : ∀ X, P'.obj X ⟶ Q'.obj X) (n : ∀ X Y (f : X ⟶ Y), P'.map f ≫ a Y ≅ a X ≫ Q'.map f)
    (ha : HEq a σ.app) (hn : HEq n (fun X Y (f : X ⟶ Y) => σ.naturality f)) {X Y : J} (f : X ⟶ Y) :
    (transport hP hQ σ a n ha hn).naturality f = n X Y f := rfl

end StrongTrans

namespace AdjEquiv

/-- The pre-whiskering `e ∘ K` of a pseudonatural adjoint equivalence `e : P ≃ Q` (pseudofunctors `J → C`) by a
pseudofunctor `K : J' → J`: hom and inv the pre-whiskered transformations `Cattrace.Pseudofunctor.StrongTrans.precomp`
(components `e.hom.app (K.obj X)`, naturality cells `e.hom.naturality (K.map f)`, on the nose), unit and counit the
invertible modifications with components `e.unitApp (K.obj X)`, `e.counitApp (K.obj X)` (their modification axioms are
those of `e.unit`, `e.counit` at `K.map f`: the naturality cells of `𝟙 (K.comp P)` and of a vertical composite of
pre-whiskerings are, by definition, those of `𝟙 P` and of the composite at `K.map f`), and the triangle identity
componentwise at `K.obj X` (as `Cattrace.Pseudofunctor.AdjEquiv.app` reads it off). Johnson–Yau, `tricat.tex`
Definition `def:transformation-tensor` with `Γ = 1`; node `def_pseudonatural_transformation_whisker`. -/
def precomp (K : J' ⥤ᵖ J) {P Q : J ⥤ᵖ C} (e : AdjEquiv P Q) : AdjEquiv (K.comp P) (K.comp Q) where
  hom := Cattrace.Pseudofunctor.StrongTrans.precomp e.hom K
  inv := Cattrace.Pseudofunctor.StrongTrans.precomp e.inv K
  unit := CategoryTheory.Pseudofunctor.StrongTrans.isoMk (fun X => AdjEquiv.unitApp e (K.obj X))
    (fun f => e.unit.hom.as.naturality (K.map f))
  counit := CategoryTheory.Pseudofunctor.StrongTrans.isoMk (fun X => AdjEquiv.counitApp e (K.obj X))
    (fun f => e.counit.hom.as.naturality (K.map f))
  left_triangle := by
    -- componentwise at `K.obj X`, as in `Cattrace.Pseudofunctor.AdjEquiv.app`; fallback: the pattern of
    -- `Cattrace.DoubleCategory.Transformation.hatAdjEquiv_left_triangle`
    apply Iso.ext
    rw [Bicategory.leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom]
    apply CategoryTheory.Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    have h := congrArg (fun m => m.as.app (K.obj X)) e.left_triangle_hom
    simp [Bicategory.leftZigzag, bicategoricalComp] at h ⊢
    exact h

@[simp] theorem precomp_hom (K : J' ⥤ᵖ J) {P Q : J ⥤ᵖ C} (e : AdjEquiv P Q) :
    (precomp K e).hom = Cattrace.Pseudofunctor.StrongTrans.precomp e.hom K := rfl
@[simp] theorem precomp_inv (K : J' ⥤ᵖ J) {P Q : J ⥤ᵖ C} (e : AdjEquiv P Q) :
    (precomp K e).inv = Cattrace.Pseudofunctor.StrongTrans.precomp e.inv K := rfl
theorem precomp_unitApp (K : J' ⥤ᵖ J) {P Q : J ⥤ᵖ C} (e : AdjEquiv P Q) (X : J') :
    AdjEquiv.unitApp (precomp K e) X = AdjEquiv.unitApp e (K.obj X) := rfl
theorem precomp_counitApp (K : J' ⥤ᵖ J) {P Q : J ⥤ᵖ C} (e : AdjEquiv P Q) (X : J') :
    AdjEquiv.counitApp (precomp K e) X = AdjEquiv.counitApp e (K.obj X) := rfl

/-- Transport of a pseudonatural adjoint equivalence `e : P ≃ Q` along equalities `P = P'`, `Q = Q'`, with the
components and naturality cells of `hom` and `inv` and the components of the unit and counit given explicitly (typed
over `P'`, `Q'`) and required (`HEq`) to be those of `e`. Every datum of the result is definitionally the given one
(`transport_homApp`, …); the axioms are those of `e`, by `subst`. The module docstring's design point 2. -/
def transport {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (e : AdjEquiv P Q)
    (a : ∀ X, P'.obj X ⟶ Q'.obj X) (n : ∀ X Y (f : X ⟶ Y), P'.map f ≫ a Y ≅ a X ≫ Q'.map f)
    (ha : HEq a e.hom.app) (hn : HEq n (fun X Y (f : X ⟶ Y) => e.hom.naturality f))
    (a' : ∀ X, Q'.obj X ⟶ P'.obj X) (n' : ∀ X Y (f : X ⟶ Y), Q'.map f ≫ a' Y ≅ a' X ≫ P'.map f)
    (ha' : HEq a' e.inv.app) (hn' : HEq n' (fun X Y (f : X ⟶ Y) => e.inv.naturality f))
    (u : ∀ X, 𝟙 (P'.obj X) ≅ a X ≫ a' X) (hu : HEq u (AdjEquiv.unitApp e))
    (c : ∀ X, a' X ≫ a X ≅ 𝟙 (Q'.obj X)) (hc : HEq c (AdjEquiv.counitApp e)) : AdjEquiv P' Q' where
  hom := Cattrace.Pseudofunctor.StrongTrans.transport hP hQ e.hom a n ha hn
  inv := Cattrace.Pseudofunctor.StrongTrans.transport hQ hP e.inv a' n' ha' hn'
  unit := CategoryTheory.Pseudofunctor.StrongTrans.isoMk u (by
    intro X Y f
    subst hP hQ
    obtain rfl : a = e.hom.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => e.hom.naturality f := eq_of_heq hn
    obtain rfl : a' = e.inv.app := eq_of_heq ha'
    obtain rfl : n' = fun X Y (f : X ⟶ Y) => e.inv.naturality f := eq_of_heq hn'
    obtain rfl : u = AdjEquiv.unitApp e := eq_of_heq hu
    exact e.unit.hom.as.naturality f)
  counit := CategoryTheory.Pseudofunctor.StrongTrans.isoMk c (by
    intro X Y f
    subst hP hQ
    obtain rfl : a = e.hom.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => e.hom.naturality f := eq_of_heq hn
    obtain rfl : a' = e.inv.app := eq_of_heq ha'
    obtain rfl : n' = fun X Y (f : X ⟶ Y) => e.inv.naturality f := eq_of_heq hn'
    obtain rfl : c = AdjEquiv.counitApp e := eq_of_heq hc
    exact e.counit.hom.as.naturality f)
  left_triangle := by
    subst hP hQ
    obtain rfl : a = e.hom.app := eq_of_heq ha
    obtain rfl : n = fun X Y (f : X ⟶ Y) => e.hom.naturality f := eq_of_heq hn
    obtain rfl : a' = e.inv.app := eq_of_heq ha'
    obtain rfl : n' = fun X Y (f : X ⟶ Y) => e.inv.naturality f := eq_of_heq hn'
    obtain rfl : u = AdjEquiv.unitApp e := eq_of_heq hu
    obtain rfl : c = AdjEquiv.counitApp e := eq_of_heq hc
    -- the transported structures are `e`'s own by the eta rule for structures (it fires; the componentwise proof of
    -- `precomp.left_triangle` would be the fallback)
    exact e.left_triangle

theorem transport_homApp {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (e : AdjEquiv P Q) a n ha hn a' n' ha' hn'
    u hu c hc (X : J) :
    AdjEquiv.homApp (transport hP hQ e a n ha hn a' n' ha' hn' u hu c hc) X = a X := rfl
theorem transport_invApp {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (e : AdjEquiv P Q) a n ha hn a' n' ha' hn'
    u hu c hc (X : J) :
    AdjEquiv.invApp (transport hP hQ e a n ha hn a' n' ha' hn' u hu c hc) X = a' X := rfl
theorem transport_unitApp {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (e : AdjEquiv P Q) a n ha hn a' n' ha' hn'
    u hu c hc (X : J) :
    AdjEquiv.unitApp (transport hP hQ e a n ha hn a' n' ha' hn' u hu c hc) X = u X := rfl
theorem transport_counitApp {P P' Q Q' : J ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (e : AdjEquiv P Q) a n ha hn a' n' ha' hn'
    u hu c hc (X : J) :
    AdjEquiv.counitApp (transport hP hQ e a n ha hn a' n' ha' hn' u hu c hc) X = c X := rfl

end AdjEquiv

end Pseudofunctor

end Cattrace
