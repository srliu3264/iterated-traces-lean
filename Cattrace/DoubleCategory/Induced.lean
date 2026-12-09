import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Horizontal

/-!
# The double category induced along a functor

DAG node `def_double_category_induced`. Let `D` be a (pseudo) double category on `D₀` (Shulman,
*Constructing symmetric monoidal bicategories*,
`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`, Definition 2.1,
lines 140-167, in the indexed presentation of `Cattrace.DoubleCategory.Basic`) and `G : E₀ ⥤ D₀` a
functor. The *induced double category* `G*D` on `E₀` is the double-categorical form of Mathlib's
`CategoryTheory.InducedCategory` (`Mathlib/CategoryTheory/InducedCategory.lean`) and
`CategoryTheory.Bicategory.InducedBicategory`; the construction is in no source. Its vertical
category is `E₀` itself; its horizontal 1-cells `A ⇸ B` are the horizontal 1-cells `G A ⇸ G B` of
`D`; its squares over `(f, g)` are the squares of `D` over `(G f, G g)`; its vertical and horizontal
compositions, units, unit squares, associator and unitors are those of `D`.

**Use.** At `D = Mod(C)` on `Mon C` (node `def_mod_double_category`, Shulman's Example 2.4 with the
monoid objects of `C` as objects) and `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)`, the inverse of
Mathlib's equivalence `ModuleCat.monModuleEquivalenceAlgebra`, this is `Mod_alg(k)`, Shulman's `Mod`
with its objects taken literally as the `k`-algebras (node `def_mod_alg_double_category`): the
0-cells of `Morita k` (node `def_morita_bicategory`) are `AlgCat k`, Mathlib's bicategory of
bimodules is indexed by `Mon (ModuleCat k)`, and the two are equivalent categories but not equal
types (the object map `AlgCat k → Mon (ModuleCat k)` is not a bijection on the nose).

## The boundaries, and why nothing is cast

The one point where the induced data are not literally those of `D` is the boundary of a square.
`G (𝟙 A) = 𝟙 (G A)` and `G (f ≫ f') = G f ≫ G f'` hold only propositionally, so the identity square
of `G*D` on `M : A ⇸ B`, which must live over `(G (𝟙 A), G (𝟙 B))`, is not `D`'s identity square,
which lives over `(𝟙 (G A), 𝟙 (G B))`, and likewise for the constraints `a`, `l`, `r` (globular in
`G*D`, so over `(G (𝟙 A), G (𝟙 B))`). `Basic.lean`'s vertical composition takes the boundary of a
composite together with the proof that it is the composite, `vcomp α β (hf : f ≫ f' = f'') hg`, so
that a square can be moved to an equal boundary *without a cast*: `α` over `(f, g)` followed by the
identity square, with the witnesses `f ≫ 𝟙 = f'`, `g ≫ 𝟙 = g'` carrying the equalities (the form of
`Cattrace.Companion.cast`, and of `DoubleFunctor.mapSq_eq_vcomp_idSq`). This module names that
operation, `Sq.transport α (p : f = f') (q : g = g')`, proves its laws (each by `subst`, since the
boundaries are determined by the proofs), and uses it exactly where the node's statement says
"`G 1_A = 1_{G A}`":

* `idSq M := Sq.transport (idSq M) (G.map_id A).symm (G.map_id B).symm`;
* `a`, `l`, `r` are `GlobularIso.induced`, the two squares of `D`'s constraint transported along
  `G.map_id`;
* `vcomp α β hf hg := vcomp α β _ _` with the witnesses `G f ≫ G f' = G (f ≫ f') = G f''` from
  `G.map_comp` and `hf` (the node's "boundary witnesses rewritten along the functoriality of `G`");
* everything else (`Hor`, `Sq`, `unit`, `unitSq`, `hcomp`, `hcompSq`) is `D`'s, by `rfl`.

Every axiom is the corresponding axiom of `D` at `G f`, `G g`, …: directly (`vcomp_assoc`,
`unitSq_comp`, `hcompSq_vcomp`, whose witnesses are proofs and never matter), or after the
transports are absorbed by the unit laws (`vcomp_transport_left`, `vcomp_transport_right`,
`hcompSq_transport`), or, for the pentagon and the triangle, by a lemma stated at an arbitrary
boundary `x` with `𝟙 = x` and proved by `subst` (`pentagon_transport`, `triangle_transport`).
`G.map (𝟙 A) ≡ 𝟙 (G.obj A)` is **not** needed as a definitional equality anywhere.

## What is defined

* `Cattrace.DoubleCategoryStruct.Sq.transport` and its laws (section "Transport").
* `Cattrace.DoubleCategory.inducedStruct G : DoubleCategoryStruct E₀`, the data, and
  `Cattrace.DoubleCategory.induced G : DoubleCategory E₀`, the double category `G*D`. A `def`, not an
  instance (it would apply to every `E₀`); a concrete carrier makes it its instance, as
  `def_mod_alg_double_category` does on `AlgCat k`. The `rfl` lemmas `induced_hor`, `induced_sq`, …
  read the structure back in `D`.
* `Cattrace.DoubleCategory.GlobularIso.induced G e`: a globular isomorphism of `D` between 1-cells
  `G A ⇸ G B`, as a globular isomorphism of `G*D`.
* `Cattrace.DoubleCategory.inducedFunctor G : DoubleFunctor E₀ D₀` (over the instance `induced G`):
  the strict double functor `G*D → D` of the node, `G` on objects and vertical 1-morphisms, the
  identity on horizontal 1-cells and squares, identity constraints `F_U = 1`, `F_⊙ = 1`.
* The horizontal bicategory `H(G*D)` (node `def_horizontal_bicategory`, `Cattrace.DoubleCategory.
  Horizontal`) is the generic instance at `induced G`; `induced_horizontal_hom` and
  `induced_horizontal_hom₂` read off that its 1-cells `a ⟶ b` are `Hor (G a) (G b)` and its 2-cells
  `M ⟶ N` are the squares of `D` over `(G (𝟙 a), G (𝟙 b))`, which `inducedGlobularEquiv` identifies
  with the globular squares of `D` over `(𝟙 (G a), 𝟙 (G b))` by transport along `G.map_id`
  (`Sq.transport_transport`, `Sq.transport_rfl`: the round trips are identities, propositionally).
* For `G = 𝟭 D₀`, `G*D` is `D`: `induced_id_hor`, …, `rfl` on every datum except the identity square
  and the constraints, which are `D`'s followed by an identity square (`induced_id_idSq`,
  `induced_id_associator_hom`, equal to `D`'s by `vcomp_id`, not by `rfl`). The library has no
  extensionality lemma for `DoubleCategory`, so the equation `induced (𝟭 D₀) = D` as structures is
  not stated.

## Conventions

Those of `Cattrace.DoubleCategory.Basic`: composition is diagrammatic, `M ⊙ N : A ⇸ C` for
`M : A ⇸ B`, `N : B ⇸ C`, `α ⊙ₘ β` the horizontal composite of squares, `vcomp α β _ _` "`α` then
`β`". Universes: `D` has objects in `Type u₁`, vertical 1-morphisms in `Type v₁`, horizontal
1-cells in `Type v₁'`, squares in `Type w₁`; `E₀ : Type u₂` with morphisms in `Type v₂`; `G*D` is a
`DoubleCategory.{w₁, v₁'} E₀`.
-/

universe w₁ v₁' v₁ u₁ v₂ u₂

open CategoryTheory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

/-! ### Transport of a square along equalities of its boundary, without a cast -/

namespace DoubleCategoryStruct

section TransportDef

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategoryStruct.{w₁, v₁'} D₀]

/-- A square `α : Sq f g M N` moved to the boundary `(f', g')` along `p : f = f'`, `q : g = g'`,
without a cast: `α` followed by the identity square of `N`, with the boundary witnesses
`f ≫ 𝟙 = f'`, `g ≫ 𝟙 = g'` carrying `p` and `q` (`Basic.lean`, "Boundaries of vertical composites";
the form of `Cattrace.Companion.cast` and of `DoubleFunctor.mapSq_eq_vcomp_idSq`). It is equal to
the `Eq.rec` transport `Sq.cast p q α` of `Cattrace.DoubleCategory.Arrows` by `vcomp_eq_cast` and
`vcomp_id`, but this module never uses that form. -/
def Sq.transport {A B C D : D₀} {f f' : A ⟶ C} {g g' : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) (p : f = f') (q : g = g') : Sq f' g' M N :=
  vcomp α (idSq N) ((Category.comp_id f).trans p) ((Category.comp_id g).trans q)

end TransportDef

section TransportLemmas

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
variable {A B C D : D₀} {M : Hor A B} {N : Hor C D}

/-- Transport along `rfl` is the identity (`vcomp_id`). -/
@[simp] theorem Sq.transport_rfl {f : A ⟶ C} {g : B ⟶ D} (α : Sq f g M N) :
    α.transport rfl rfl = α :=
  DoubleCategory.vcomp_id α

/-- Transports compose. -/
theorem Sq.transport_transport {f f' f'' : A ⟶ C} {g g' g'' : B ⟶ D} (α : Sq f g M N)
    (p : f = f') (q : g = g') (p' : f' = f'') (q' : g' = g'') :
    (α.transport p q).transport p' q' = α.transport (p.trans p') (q.trans q') := by
  subst p q p' q'
  simp only [Sq.transport_rfl]

/-- Transport is injective. -/
theorem Sq.transport_inj {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g')
    {α β : Sq f g M N} : α.transport p q = β.transport p q ↔ α = β := by
  subst p q
  simp only [Sq.transport_rfl]

/-- Moving a transport to the other side of an equation. -/
theorem Sq.transport_eq_iff {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g')
    {α : Sq f g M N} {β : Sq f' g' M N} :
    α.transport p q = β ↔ α = β.transport p.symm q.symm := by
  subst p q
  simp only [Sq.transport_rfl]

/-- The squares over `(f, g)` and over `(f', g')` correspond bijectively along `p : f = f'`,
`q : g = g'`, by transport in both directions. -/
def Sq.transportEquiv {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g') :
    Sq f g M N ≃ Sq f' g' M N where
  toFun α := α.transport p q
  invFun β := β.transport p.symm q.symm
  left_inv α := by subst p q; simp only [Sq.transport_rfl]
  right_inv β := by subst p q; simp only [Sq.transport_rfl]

/-- A transported first factor of a vertical composite is absorbed: the composite is the composite
of the factors, over the same boundary, whatever witnesses present it (`id_vcomp` after `subst`). -/
theorem vcomp_transport_left {E F : D₀} {P : Hor E F} {f a : A ⟶ C} {g b : B ⟶ D} {f' : C ⟶ E}
    {g' : D ⟶ F} {c : A ⟶ E} {d : B ⟶ F} (α : Sq f g M N) (β : Sq f' g' N P) (p : f = a) (q : g = b)
    (h : a ≫ f' = c) (k : b ≫ g' = d) :
    vcomp (α.transport p q) β h k =
      vcomp α β ((congrArg (· ≫ f') p).trans h) ((congrArg (· ≫ g') q).trans k) := by
  subst p q
  rw [Sq.transport_rfl]

/-- A transported second factor of a vertical composite is absorbed. -/
theorem vcomp_transport_right {E F : D₀} {P : Hor E F} {f : A ⟶ C} {g : B ⟶ D} {f' a' : C ⟶ E}
    {g' b' : D ⟶ F} {c : A ⟶ E} {d : B ⟶ F} (α : Sq f g M N) (β : Sq f' g' N P) (p : f' = a')
    (q : g' = b') (h : f ≫ a' = c) (k : g ≫ b' = d) :
    vcomp α (β.transport p q) h k =
      vcomp α β ((congrArg (f ≫ ·) p).trans h) ((congrArg (g ≫ ·) q).trans k) := by
  subst p q
  rw [Sq.transport_rfl]

/-- The vertical composite of two transported squares is the transport of the composite, over any
presentations `w`, `r` of the boundaries. -/
theorem vcomp_transport_transport {E F : D₀} {P : Hor E F} {f a : A ⟶ C} {g b : B ⟶ D}
    {f' a' : C ⟶ E} {g' b' : D ⟶ F} {c c₀ : A ⟶ E} {d d₀ : B ⟶ F} (α : Sq f g M N) (β : Sq f' g' N P)
    (p : f = a) (q : g = b) (p' : f' = a') (q' : g' = b') (h : a ≫ a' = c) (k : b ≫ b' = d)
    (w : f ≫ f' = c₀) (w' : g ≫ g' = d₀) (r : c₀ = c) (s : d₀ = d) :
    vcomp (α.transport p q) (β.transport p' q') h k = (vcomp α β w w').transport r s := by
  subst p q p' q' r s
  simp only [Sq.transport_rfl]

/-- A vertical composite over a boundary `c` presented by `h` is the transport along `r : c₀ = c` of
the composite over `c₀` (the witnessed composition is the transport of the literal one). -/
theorem vcomp_eq_transport {E F : D₀} {P : Hor E F} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {c c₀ : A ⟶ E} {d d₀ : B ⟶ F} (α : Sq f g M N) (β : Sq f' g' N P) (h : f ≫ f' = c)
    (k : g ≫ g' = d) (w : f ≫ f' = c₀) (w' : g ≫ g' = d₀) (r : c₀ = c) (s : d₀ = d) :
    vcomp α β h k = (vcomp α β w w').transport r s := by
  subst r s
  rw [Sq.transport_rfl]

/-- Transport commutes with horizontal composition. -/
theorem hcompSq_transport {A' B' C' : D₀} {f a : A ⟶ A'} {g b : B ⟶ B'} {h c : C ⟶ C'} {M : Hor A B}
    {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'} (α : Sq f g M M') (β : Sq g h N N') (p : f = a)
    (q : g = b) (r : h = c) :
    hcompSq (α.transport p q) (β.transport q r) = (hcompSq α β).transport p r := by
  subst p q r
  simp only [Sq.transport_rfl]

/-- The transport of `U_f` along `p : f = f'` is `U_{f'}`. -/
theorem unitSq_transport {f f' : A ⟶ B} (p : f = f') : (unitSq f).transport p p = unitSq f' := by
  subst p
  exact Sq.transport_rfl _

/-- The naturality of `a` in `D` with the two associator squares transported to boundaries
`x_A, x_D, x_{A'}, x_{D'}` equal to the identities, over any witnesses `f ≫ x_{A'} = f`,
`x_A ≫ f = f`, …: the form the naturality of `G*D`'s associator takes in `D`, by `subst`. -/
theorem associator_naturality_transport {A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {k : D ⟶ D'} {M : Hor A B} {N : Hor B C} {P : Hor C D} {M' : Hor A' B'} {N' : Hor B' C'}
    {P' : Hor C' D'} (α : Sq f g M M') (β : Sq g h N N') (γ : Sq h k P P') {xA : A ⟶ A} {xD : D ⟶ D}
    {xA' : A' ⟶ A'} {xD' : D' ⟶ D'} (eA : 𝟙 A = xA) (eD : 𝟙 D = xD) (eA' : 𝟙 A' = xA')
    (eD' : 𝟙 D' = xD') (w : f ≫ xA' = f) (w' : k ≫ xD' = k) (v : xA ≫ f = f) (v' : xD ≫ k = k) :
    vcomp (hcompSq (hcompSq α β) γ) ((DoubleCategory.associator M' N' P').hom.transport eA' eD') w w' =
      vcomp ((DoubleCategory.associator M N P).hom.transport eA eD) (hcompSq α (hcompSq β γ)) v v' := by
  subst eA eD eA' eD'
  simp only [Sq.transport_rfl]
  exact DoubleCategory.associator_naturality α β γ

/-- The naturality of `l` in `D` with the two unitor squares transported, by `subst`. -/
theorem leftUnitor_naturality_transport {A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B}
    {M' : Hor A' B'} (α : Sq f g M M') {xA : A ⟶ A} {xB : B ⟶ B} {xA' : A' ⟶ A'} {xB' : B' ⟶ B'}
    (eA : 𝟙 A = xA) (eB : 𝟙 B = xB) (eA' : 𝟙 A' = xA') (eB' : 𝟙 B' = xB') (w : f ≫ xA' = f)
    (w' : g ≫ xB' = g) (v : xA ≫ f = f) (v' : xB ≫ g = g) :
    vcomp (hcompSq (unitSq f) α) ((DoubleCategory.leftUnitor M').hom.transport eA' eB') w w' =
      vcomp ((DoubleCategory.leftUnitor M).hom.transport eA eB) α v v' := by
  subst eA eB eA' eB'
  simp only [Sq.transport_rfl]
  exact DoubleCategory.leftUnitor_naturality α

/-- The naturality of `r` in `D` with the two unitor squares transported, by `subst`. -/
theorem rightUnitor_naturality_transport {A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B}
    {M' : Hor A' B'} (α : Sq f g M M') {xA : A ⟶ A} {xB : B ⟶ B} {xA' : A' ⟶ A'} {xB' : B' ⟶ B'}
    (eA : 𝟙 A = xA) (eB : 𝟙 B = xB) (eA' : 𝟙 A' = xA') (eB' : 𝟙 B' = xB') (w : f ≫ xA' = f)
    (w' : g ≫ xB' = g) (v : xA ≫ f = f) (v' : xB ≫ g = g) :
    vcomp (hcompSq α (unitSq g)) ((DoubleCategory.rightUnitor M').hom.transport eA' eB') w w' =
      vcomp ((DoubleCategory.rightUnitor M).hom.transport eA eB) α v v' := by
  subst eA eB eA' eB'
  simp only [Sq.transport_rfl]
  exact DoubleCategory.rightUnitor_naturality α

/-- The shape of a double functor's `map_associator` when the functor is the identity on 1-cells and
squares and its constraints are identities: for any `x` equal to `a_{M,N,P}`,
`(1 ⊙ 1) then (1 then x) = a then ((1 ⊙ 1) then 1)` (`hcompSq_id` and the unit laws of `gcomp`). -/
theorem strict_map_associator_shape (M : Hor A B) (N : Hor B C) (P : Hor C D)
    {x : Sq (𝟙 A) (𝟙 D) ((M ⊙ N) ⊙ P) (M ⊙ (N ⊙ P))} (h : x = (DoubleCategory.associator M N P).hom) :
    gcomp (hcompSq (idSq (M ⊙ N)) (idSq P)) (gcomp (idSq ((M ⊙ N) ⊙ P)) x) =
      gcomp (DoubleCategory.associator M N P).hom
        (gcomp (hcompSq (idSq M) (idSq (N ⊙ P))) (idSq (M ⊙ (N ⊙ P)))) := by
  subst h
  simp only [DoubleCategory.hcompSq_id, DoubleCategory.gcomp_id, DoubleCategory.id_gcomp]

/-- The shape of `map_leftUnitor` for a double functor that is the identity on squares with identity
constraints: `(1 ⊙ 1) then (1 then x) = l` for `x = l_M`. -/
theorem strict_map_leftUnitor_shape (M : Hor A B) {x : Sq (𝟙 A) (𝟙 B) (unit A ⊙ M) M}
    (h : x = (DoubleCategory.leftUnitor M).hom) :
    gcomp (hcompSq (idSq (unit A)) (idSq M)) (gcomp (idSq (unit A ⊙ M)) x) =
      (DoubleCategory.leftUnitor M).hom := by
  subst h
  simp only [DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]

/-- The shape of `map_rightUnitor` for a double functor that is the identity on squares with identity
constraints: `(1 ⊙ 1) then (1 then x) = r` for `x = r_M`. -/
theorem strict_map_rightUnitor_shape (M : Hor A B) {x : Sq (𝟙 A) (𝟙 B) (M ⊙ unit B) M}
    (h : x = (DoubleCategory.rightUnitor M).hom) :
    gcomp (hcompSq (idSq M) (idSq (unit B))) (gcomp (idSq (M ⊙ unit B)) x) =
      (DoubleCategory.rightUnitor M).hom := by
  subst h
  simp only [DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]

/-- The vertical composite of two globular squares transported to a boundary `(x, y)` with
`𝟙 A = x`, `𝟙 B = y` is the transport of their globular composite `gcomp`, whatever witnesses
`x ≫ x = x`, `y ≫ y = y` present it. -/
theorem gcomp_transport {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P)
    {x : A ⟶ A} {y : B ⟶ B} (p : 𝟙 A = x) (q : 𝟙 B = y) (w : x ≫ x = x) (w' : y ≫ y = y) :
    vcomp (α.transport p q) (β.transport p q) w w' = (gcomp α β).transport p q := by
  subst p q
  simp only [Sq.transport_rfl]

/-- The pentagon of `D` with every globular square transported to boundaries `x_A, x_B, x_D, x_E`
equal to the identities, over any witnesses `x ≫ x = x`: the form the pentagon of `G*D` takes in
`D`, proved from `D`'s pentagon by `subst`. -/
theorem pentagon_transport {E : D₀} (M : Hor A B) (N : Hor B C) (P : Hor C D) (Q : Hor D E)
    {xA : A ⟶ A} {xB : B ⟶ B} {xD : D ⟶ D} {xE : E ⟶ E} (eA : 𝟙 A = xA) (eB : 𝟙 B = xB)
    (eD : 𝟙 D = xD) (eE : 𝟙 E = xE) (w : xA ≫ xA = xA) (w' : xE ≫ xE = xE) :
    vcomp (hcompSq ((DoubleCategory.associator M N P).hom.transport eA eD) ((idSq Q).transport eD eE))
        (vcomp ((DoubleCategory.associator M (N ⊙ P) Q).hom.transport eA eE)
          (hcompSq ((idSq M).transport eA eB) ((DoubleCategory.associator N P Q).hom.transport eB eE))
          w w')
        w w' =
      vcomp ((DoubleCategory.associator (M ⊙ N) P Q).hom.transport eA eE)
        ((DoubleCategory.associator M N (P ⊙ Q)).hom.transport eA eE) w w' := by
  subst eA eB eD eE
  simp only [Sq.transport_rfl]
  exact DoubleCategory.pentagon M N P Q

/-- The triangle of `D` with every globular square transported to boundaries equal to the
identities, over any witnesses: the form the triangle of `G*D` takes in `D`, by `subst`. -/
theorem triangle_transport (M : Hor A B) (N : Hor B C) {xA : A ⟶ A} {xB : B ⟶ B} {xC : C ⟶ C}
    (eA : 𝟙 A = xA) (eB : 𝟙 B = xB) (eC : 𝟙 C = xC) (w : xA ≫ xA = xA) (w' : xC ≫ xC = xC) :
    vcomp ((DoubleCategory.associator M (unit B) N).hom.transport eA eC)
        (hcompSq ((idSq M).transport eA eB) ((DoubleCategory.leftUnitor N).hom.transport eB eC))
        w w' =
      hcompSq ((DoubleCategory.rightUnitor M).hom.transport eA eB) ((idSq N).transport eB eC) := by
  subst eA eB eC
  simp only [Sq.transport_rfl]
  exact DoubleCategory.triangle M N

end TransportLemmas

end DoubleCategoryStruct

/-! ### The induced double category -/

namespace DoubleCategory

section Induced

variable {D₀ : Type u₁} [Category.{v₁} D₀] {E₀ : Type u₂} [Category.{v₂} E₀] (G : E₀ ⥤ D₀)

set_option warn.classDefReducibility false in
/-- The data of the double category `G*D` on `E₀` induced along `G : E₀ ⥤ D₀` from a double category
`D` on `D₀` (the node `def_double_category_induced`; the double-categorical form of Mathlib's
`InducedCategory`): the vertical category is `E₀` itself; the horizontal 1-cells `A ⇸ B` are the
1-cells `G A ⇸ G B` of `D`; the squares over `(f, g)` are the squares of `D` over `(G f, G g)`; the
identity square of `M` is `D`'s, moved to the boundary `(G (𝟙 A), G (𝟙 B))` along `G.map_id`
(`Sq.transport`); the vertical composite of `α` over `(G f, G g)` and `β` over `(G f', G g')` with
`hf : f ≫ f' = f''`, `hg : g ≫ g' = g''` is `D`'s, with the witnesses
`G f ≫ G f' = G (f ≫ f') = G f''` from `G.map_comp` and `hf`; the units `U_A := U_{G A}`, the unit
squares `U_f := U_{G f}` and the horizontal composition of 1-cells and squares are those of `D`. -/
def inducedStruct [DoubleCategoryStruct.{w₁, v₁'} D₀] : DoubleCategoryStruct.{w₁, v₁'} E₀ where
  Hor A B := Hor (G.obj A) (G.obj B)
  Sq f g M N := Sq (G.map f) (G.map g) M N
  idSq M := (idSq M).transport (G.map_id _).symm (G.map_id _).symm
  vcomp α β hf hg :=
    vcomp α β ((G.map_comp _ _).symm.trans (congrArg G.map hf))
      ((G.map_comp _ _).symm.trans (congrArg G.map hg))
  unit A := unit (G.obj A)
  unitSq f := unitSq (G.map f)
  hcomp M N := M ⊙ N
  hcompSq α β := α ⊙ₘ β

variable [DoubleCategory.{w₁, v₁'} D₀]

/-- A globular isomorphism `e : M ≅ N` of `D` between 1-cells `M N : G A ⇸ G B`, read as a globular
isomorphism of `G*D` between the same 1-cells `A ⇸ B`: its squares are `e.hom`, `e.inv` moved from
`(𝟙 (G A), 𝟙 (G B))` to `(G (𝟙 A), G (𝟙 B))` along `G.map_id`, and the two inverse equations are
`e`'s, by `gcomp_transport`. The constraints `a`, `l`, `r` of `G*D` are those of `D` in this form.
(Reducible, so that `(GlobularIso.induced G e).hom` unfolds wherever a square of `G*D` is compared
with one of `D`; `induced_hom`, `induced_inv` state the unfolding.) -/
@[reducible] def GlobularIso.induced {A B : E₀} {M N : Hor (G.obj A) (G.obj B)} (e : GlobularIso M N) :
    @GlobularIso E₀ _ (inducedStruct G) A B M N :=
  letI := inducedStruct G
  { hom := e.hom.transport (G.map_id A).symm (G.map_id B).symm
    inv := e.inv.transport (G.map_id A).symm (G.map_id B).symm
    hom_inv_id :=
      (gcomp_transport e.hom e.inv _ _ _ _).trans
        (congrArg (fun x => Sq.transport x (G.map_id A).symm (G.map_id B).symm) e.hom_inv_id)
    inv_hom_id :=
      (gcomp_transport e.inv e.hom _ _ _ _).trans
        (congrArg (fun x => Sq.transport x (G.map_id A).symm (G.map_id B).symm) e.inv_hom_id) }

@[simp] theorem GlobularIso.induced_hom {A B : E₀} {M N : Hor (G.obj A) (G.obj B)}
    (e : GlobularIso M N) :
    @GlobularIso.hom E₀ _ (inducedStruct G) A B M N (GlobularIso.induced G e) =
      e.hom.transport (G.map_id A).symm (G.map_id B).symm := rfl

@[simp] theorem GlobularIso.induced_inv {A B : E₀} {M N : Hor (G.obj A) (G.obj B)}
    (e : GlobularIso M N) :
    @GlobularIso.inv E₀ _ (inducedStruct G) A B M N (GlobularIso.induced G e) =
      e.inv.transport (G.map_id A).symm (G.map_id B).symm := rfl

set_option warn.classDefReducibility false in
/-- The double category `G*D` on `E₀` induced along `G : E₀ ⥤ D₀` from the double category `D` on
`D₀` (the node `def_double_category_induced`; the double-categorical form of Mathlib's
`CategoryTheory.InducedCategory`, `Mathlib/CategoryTheory/InducedCategory.lean`, and
`InducedBicategory`; the construction is in no source): the data `inducedStruct G`, the associator
and unitors those of `D` as globular isomorphisms of `G*D` (`GlobularIso.induced`), and every axiom
the corresponding axiom of `D` at `G f`, `G g`, …, with the boundary witnesses rewritten along the
functoriality of `G`: `vcomp_assoc`, `unitSq_comp` and `hcompSq_vcomp` are `D`'s with other
witnesses (proofs, which never matter); `vcomp_id`, `id_vcomp`, `unitSq_id` and `hcompSq_id` are
`D`'s once the transported identity squares are absorbed by the unit laws (`vcomp_transport_left`,
`vcomp_transport_right`, `hcompSq_transport`, `unitSq_transport`); the three naturalities, the
pentagon and the triangle are `D`'s stated at arbitrary boundaries equal to the identities and
proved by `subst` (`associator_naturality_transport`, …, `pentagon_transport`, `triangle_transport`).

A `def` and not an instance, since it would apply to every category `E₀`; a concrete carrier makes
it its instance (`def_mod_alg_double_category`: `AlgCat k` along `inverse : AlgCat k ⥤ Mon (ModuleCat k)`
from `Mod(ModuleCat k)`).

Deliberately semireducible, not instance-reducible (Lean's advice for a `def` of class type, silenced
here): if instance resolution could unfold `Hor A B` of `G*D` to `Hor (G A) (G B)` of `D`, a goal
`Category (Hor A B)` would be solved by `D`'s category of globular squares (over `(𝟙 (G A), 𝟙 (G B))`)
in place of `G*D`'s (over `(G (𝟙 A), G (𝟙 B))`), the trap `Cattrace.DoubleCategory.Horizontal`'s
docstring describes; so `rw`/`simp` read the structure through the `rfl` lemmas below, and `exact`,
`rfl` and the term-mode proofs unfold it as a definition. -/
def induced : DoubleCategory.{w₁, v₁'} E₀ where
  toDoubleCategoryStruct := inducedStruct G
  vcomp_id _ :=
    (vcomp_transport_right (D₀ := D₀) _ _ _ _ _ _).trans (DoubleCategory.vcomp_id _)
  id_vcomp _ :=
    (vcomp_transport_left (D₀ := D₀) _ _ _ _ _ _).trans (DoubleCategory.id_vcomp _)
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    DoubleCategory.vcomp_assoc (D₀ := D₀) α β γ _ _ _ _ _ _ _ _
  unitSq_id A :=
    (unitSq_transport (D₀ := D₀) (G.map_id A).symm).symm.trans
      (congrArg (fun x => Sq.transport x (G.map_id A).symm (G.map_id A).symm)
        (DoubleCategory.unitSq_id (G.obj A)))
  unitSq_comp _ := DoubleCategory.unitSq_comp (D₀ := D₀) _
  hcompSq_id _ _ :=
    (hcompSq_transport (D₀ := D₀) _ _ _ _ _).trans
      (congrArg (fun x => Sq.transport x _ _) (DoubleCategory.hcompSq_id _ _))
  hcompSq_vcomp α β α' β' _ _ _ := DoubleCategory.hcompSq_vcomp (D₀ := D₀) α β α' β' _ _ _
  associator M N P := GlobularIso.induced G (DoubleCategory.associator M N P)
  leftUnitor M := GlobularIso.induced G (DoubleCategory.leftUnitor M)
  rightUnitor M := GlobularIso.induced G (DoubleCategory.rightUnitor M)
  associator_naturality α β γ :=
    associator_naturality_transport (D₀ := D₀) α β γ (G.map_id _).symm (G.map_id _).symm
      (G.map_id _).symm (G.map_id _).symm _ _ _ _
  leftUnitor_naturality α :=
    leftUnitor_naturality_transport (D₀ := D₀) α (G.map_id _).symm (G.map_id _).symm
      (G.map_id _).symm (G.map_id _).symm _ _ _ _
  rightUnitor_naturality α :=
    rightUnitor_naturality_transport (D₀ := D₀) α (G.map_id _).symm (G.map_id _).symm
      (G.map_id _).symm (G.map_id _).symm _ _ _ _
  pentagon _ _ _ _ := pentagon_transport (D₀ := D₀) _ _ _ _ _ _ _ _ _ _
  triangle _ _ := triangle_transport (D₀ := D₀) _ _ _ _ _ _ _

/-! The structure of `G*D` read back in `D`: `rfl` lemmas (not `simp` lemmas), stated on the
squares of `G*D`, with `D`'s operations written with `(D₀ := D₀)` where the two readings would
otherwise be ambiguous. -/

section API

variable {A B C D E F : E₀}

theorem induced_hor (A B : E₀) : (induced G).Hor A B = Hor (G.obj A) (G.obj B) := rfl

theorem induced_sq (f : A ⟶ C) (g : B ⟶ D) (M : Hor (G.obj A) (G.obj B)) (N : Hor (G.obj C) (G.obj D)) :
    (induced G).Sq f g M N = Sq (G.map f) (G.map g) M N := rfl

/-- The identity square of `G*D` is `D`'s, moved to `(G (𝟙 A), G (𝟙 B))` along `G.map_id`. -/
theorem induced_idSq (M : Hor (G.obj A) (G.obj B)) :
    (induced G).idSq M = (idSq M).transport (G.map_id A).symm (G.map_id B).symm := rfl

/-- The vertical composition of `G*D` is `D`'s, with the witnesses from `G.map_comp`. -/
theorem induced_vcomp {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F} {f'' : A ⟶ E} {g'' : B ⟶ F}
    {M : (induced G).Hor A B} {N : (induced G).Hor C D} {P : (induced G).Hor E F}
    (α : (induced G).Sq f g M N) (β : (induced G).Sq f' g' N P) (hf : f ≫ f' = f'')
    (hg : g ≫ g' = g'') :
    (induced G).vcomp α β hf hg =
      vcomp (D₀ := D₀) α β ((G.map_comp f f').symm.trans (congrArg G.map hf))
        ((G.map_comp g g').symm.trans (congrArg G.map hg)) := rfl

theorem induced_unit (A : E₀) : (induced G).unit A = unit (G.obj A) := rfl

theorem induced_unitSq (f : A ⟶ B) : (induced G).unitSq f = unitSq (G.map f) := rfl

theorem induced_hcomp (M : Hor (G.obj A) (G.obj B)) (N : Hor (G.obj B) (G.obj C)) :
    (induced G).hcomp M N = M ⊙ N := rfl

theorem induced_hcompSq {f : A ⟶ D} {g : B ⟶ E} {h : C ⟶ F} {M : (induced G).Hor A B}
    {N : (induced G).Hor B C} {M' : (induced G).Hor D E} {N' : (induced G).Hor E F}
    (α : (induced G).Sq f g M M') (β : (induced G).Sq g h N N') :
    (induced G).hcompSq α β = hcompSq (D₀ := D₀) α β := rfl

theorem induced_associator (M : Hor (G.obj A) (G.obj B)) (N : Hor (G.obj B) (G.obj C))
    (P : Hor (G.obj C) (G.obj D)) :
    (induced G).associator M N P = GlobularIso.induced G (DoubleCategory.associator M N P) := rfl

theorem induced_leftUnitor (M : Hor (G.obj A) (G.obj B)) :
    (induced G).leftUnitor M = GlobularIso.induced G (DoubleCategory.leftUnitor M) := rfl

theorem induced_rightUnitor (M : Hor (G.obj A) (G.obj B)) :
    (induced G).rightUnitor M = GlobularIso.induced G (DoubleCategory.rightUnitor M) := rfl

/-- A globular square of `G*D` (over `(𝟙 A, 𝟙 B)`, that is over `(G (𝟙 A), G (𝟙 B))` in `D`) is a
globular square of `D` over `(𝟙 (G A), 𝟙 (G B))` transported along `G.map_id`, and conversely:
the 2-cells of `H(G*D)` against those of `H(D)` between the same 1-cells. -/
def inducedGlobularEquiv (A B : E₀) (M N : Hor (G.obj A) (G.obj B)) :
    Sq (𝟙 (G.obj A)) (𝟙 (G.obj B)) M N ≃ (induced G).Sq (𝟙 A) (𝟙 B) M N :=
  Sq.transportEquiv (G.map_id A).symm (G.map_id B).symm

/-- The identity square of `G*D` corresponds to the identity square of `D`. -/
theorem inducedGlobularEquiv_idSq (A B : E₀) (M : Hor (G.obj A) (G.obj B)) :
    inducedGlobularEquiv G A B M M (idSq M) = (induced G).idSq M := rfl

end API

/-! ### The strict double functor `G*D → D` -/

/-- The canonical double functor `G*D → D` (the node: "a strict double functor `G*D → D`, `G` on `E₀`
and the identity on horizontal 1-cells and squares, with identity constraints"; the double-categorical
form of Mathlib's `CategoryTheory.inducedFunctor`): `G` on objects and vertical 1-morphisms, the
identity on horizontal 1-cells, on squares the identity up to the boundary presentation (`mapSq α hf hg`
is `α` moved along `hf : G f = f'`, `hg : G g = g'`, so `mapSq α rfl rfl = α`), `F_U = 1` and `F_⊙ = 1`.
Its axioms are those of `DoubleFunctor.id`: `mapSq_id` is `Sq.transport_transport` and
`Sq.transport_rfl`, `mapSq_vcomp` is `vcomp_transport_transport`, and the five constraint axioms are
the unit laws of `D` (`vcomp_id`, `id_vcomp`, `hcompSq_id`, `gcomp_id`, `id_gcomp`, through the
`strict_map_*_shape` lemmas). -/
def inducedFunctor : @DoubleFunctor E₀ _ (induced G) D₀ _ _ :=
  letI := induced G
  { toFunctor := G
    mapHor := fun M => M
    mapSq := fun α _ _ hf hg => Sq.transport (D₀ := D₀) α hf hg
    mapSq_id := fun _ => (Sq.transport_transport _ _ _ _ _).trans (Sq.transport_rfl _)
    mapSq_vcomp := fun α β hf hg _ _ h k =>
      (vcomp_transport_transport (D₀ := D₀) α β rfl rfl rfl rfl
        ((G.map_comp _ _).symm.trans ((congrArg G.map hf).trans h))
        ((G.map_comp _ _).symm.trans ((congrArg G.map hg).trans k))
        ((G.map_comp _ _).symm.trans (congrArg G.map hf))
        ((G.map_comp _ _).symm.trans (congrArg G.map hg)) h k).symm
    mapUnit := fun _ => GlobularIso.refl _
    mapHcomp := fun _ _ => GlobularIso.refl _
    mapUnit_naturality := fun _ =>
      (DoubleCategory.vcomp_id _).trans
        ((DoubleCategory.id_vcomp _).trans (Sq.transport_rfl _)).symm
    mapHcomp_naturality := fun α β =>
      (DoubleCategory.vcomp_id _).trans
        (((hcompSq_transport (D₀ := D₀) α β rfl rfl rfl).trans (Sq.transport_rfl _)).trans
          ((DoubleCategory.id_vcomp _).trans (Sq.transport_rfl _)).symm)
    map_associator := fun M N P =>
      strict_map_associator_shape (D₀ := D₀) M N P
        ((Sq.transport_transport _ (G.map_id _).symm (G.map_id _).symm _ _).trans (Sq.transport_rfl _))
    map_leftUnitor := fun M =>
      strict_map_leftUnitor_shape (D₀ := D₀) M
        ((Sq.transport_transport _ (G.map_id _).symm (G.map_id _).symm _ _).trans (Sq.transport_rfl _))
    map_rightUnitor := fun M =>
      strict_map_rightUnitor_shape (D₀ := D₀) M
        ((Sq.transport_transport _ (G.map_id _).symm (G.map_id _).symm _ _).trans (Sq.transport_rfl _)) }

section FunctorAPI

variable {A B C D : E₀}

theorem inducedFunctor_obj (A : E₀) : letI := induced G; (inducedFunctor G).obj A = G.obj A := rfl

theorem inducedFunctor_map (f : A ⟶ B) : letI := induced G; (inducedFunctor G).map f = G.map f := rfl

theorem inducedFunctor_mapHor (M : Hor (G.obj A) (G.obj B)) :
    letI := induced G; (inducedFunctor G).mapHor M = M := rfl

/-- `G*D → D` on a square, over the literal boundary: the square itself. -/
theorem inducedFunctor_mapSq {f : A ⟶ C} {g : B ⟶ D} {M : (induced G).Hor A B} {N : (induced G).Hor C D}
    (α : (induced G).Sq f g M N) :
    letI := induced G; (inducedFunctor G).mapSq α rfl rfl = α :=
  Sq.transport_rfl _

theorem inducedFunctor_mapUnit (A : E₀) :
    letI := induced G; (inducedFunctor G).mapUnit A = GlobularIso.refl _ := rfl

theorem inducedFunctor_mapHcomp (M : Hor (G.obj A) (G.obj B)) (N : Hor (G.obj B) (G.obj C)) :
    letI := induced G; (inducedFunctor G).mapHcomp M N = GlobularIso.refl _ := rfl

end FunctorAPI

/-! ### The horizontal bicategory `H(G*D)`

`H(G*D)` is the generic instance `Cattrace.DoubleCategory.Horizontal.bicategory` at `induced G`
(node `def_horizontal_bicategory`); the node's description of it is read off by `rfl`. -/

section Horizontal

/-- The 1-cells `a ⟶ b` of `H(G*D)` are the horizontal 1-cells `G a ⇸ G b` of `D`. -/
theorem induced_horizontal_hom (a b : Horizontal E₀) :
    letI := induced G
    (a ⟶ b) = Hor (G.obj a.as) (G.obj b.as) := rfl

/-- The 2-cells `M ⟶ N` of `H(G*D)` between 1-cells `M N : a ⟶ b` are the squares of `D` over
`(G (𝟙 a), G (𝟙 b))`, which `inducedGlobularEquiv` identifies with the globular squares of `D` over
`(𝟙 (G a), 𝟙 (G b))`, the 2-cells of `H(D)`, by transport along `G.map_id`. -/
theorem induced_horizontal_hom₂ (a b : Horizontal E₀) (M N : Hor (G.obj a.as) (G.obj b.as)) :
    letI := induced G
    @Quiver.Hom (a ⟶ b) (Horizontal.globularCategory a b).toCategoryStruct.toQuiver M N =
      Sq (G.map (𝟙 a.as)) (G.map (𝟙 b.as)) M N := rfl

end Horizontal

end Induced

/-! ### `G = 𝟭`: the induced double category is `D`

Every datum of `induced (𝟭 D₀)` is `D`'s by `rfl`, except the identity square and the constraints,
which are `D`'s followed by an identity square over `𝟙 ≫ 𝟙 = 𝟙` (`Sq.transport` along `rfl`-proofs of
`𝟙 = 𝟙`): equal to `D`'s by `vcomp_id`, not by `rfl`. The library has no extensionality lemma for
`DoubleCategory`, so the equation of the two structures is not stated. -/

section Identity

variable (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

theorem induced_id_hor (A B : D₀) : (induced (𝟭 D₀)).Hor A B = Hor A B := rfl

theorem induced_id_sq {A B C D : D₀} (f : A ⟶ C) (g : B ⟶ D) (M : Hor A B) (N : Hor C D) :
    (induced (𝟭 D₀)).Sq f g M N = Sq f g M N := rfl

theorem induced_id_unit (A : D₀) : (induced (𝟭 D₀)).unit A = unit A := rfl

theorem induced_id_unitSq {A B : D₀} (f : A ⟶ B) : (induced (𝟭 D₀)).unitSq f = unitSq f := rfl

theorem induced_id_hcomp {A B C : D₀} (M : Hor A B) (N : Hor B C) :
    (induced (𝟭 D₀)).hcomp M N = M ⊙ N := rfl

theorem induced_id_hcompSq {A B C A' B' C' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} {M : Hor A B}
    {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'} (α : Sq f g M M') (β : Sq g h N N') :
    (induced (𝟭 D₀)).hcompSq α β = hcompSq α β := rfl

theorem induced_id_vcomp {A B C D E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f'' : A ⟶ E} {g'' : B ⟶ F} {M : Hor A B} {N : Hor C D} {P : Hor E F} (α : Sq f g M N)
    (β : Sq f' g' N P) (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (induced (𝟭 D₀)).vcomp α β hf hg = vcomp α β hf hg := rfl

/-- The identity square of `induced (𝟭 D₀)` is `D`'s followed by `D`'s: equal to it by `vcomp_id`. -/
theorem induced_id_idSq {A B : D₀} (M : Hor A B) : (induced (𝟭 D₀)).idSq M = idSq M :=
  DoubleCategory.vcomp_id _

/-- The associator of `induced (𝟭 D₀)` is `D`'s followed by an identity square. -/
theorem induced_id_associator_hom {A B C D : D₀} (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    @GlobularIso.hom D₀ _ (inducedStruct (𝟭 D₀)) _ _ _ _ ((induced (𝟭 D₀)).associator M N P) =
      (DoubleCategory.associator M N P).hom :=
  DoubleCategory.vcomp_id _

end Identity

end DoubleCategory

end Cattrace
