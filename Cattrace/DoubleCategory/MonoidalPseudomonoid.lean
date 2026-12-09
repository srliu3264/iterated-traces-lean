import Cattrace.DoubleCategory.SymmetricMonoidal
import Cattrace.DoubleCategory.Prod
import Cattrace.DoubleCategory.TransformationIso

/-!
# A monoidal double category is a pseudomonoid in `Dbl`

DAG node `lem_monoidal_double_category_pseudomonoid` (G4): Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`),
Definition 2.9, lines 357-377 (the pseudomonoid form: "a monoidal double category is a pseudomonoid
in `Dbl`", a double functor `⊗ : D × D → D`, a unit, invertible transformations `a`, `l`, `r` with
the usual axioms; braided and symmetric with `s : ⊗ ⇒ ⊗ ∘ τ`) read in the direction opposite to
his unpacking of lines 378-498: the unpacked data of `Cattrace.MonoidalDoubleCategory` (node
`def_monoidal_double_category`, items (1)-(6)) and `Cattrace.SymmetricMonoidalDoubleCategory`
(node `def_symmetric_monoidal_double_category`, items (7)-(10)) assemble into the pseudomonoid.
This is the repackaging the proof of Shulman's Theorem 5.1 uses silently (lines 1682-1685, node
`shulman_symmetric_5_1`, step 1), and the Mac Lane axioms of the pseudomonoid are the axioms of the
monoidal categories `D₀` (Mathlib's) and `D₁` (the fields of the classes).

## What is here

* **(a)** `MonoidalDoubleCategory.tensorFunctor : DoubleFunctor (D₀ × D₀) D₀`: `⊗` as a double
  functor on the product double category (`Cattrace.DoubleCategory.prod`), with `F₀` Mathlib's
  `MonoidalCategory.tensor D₀`, `F₁` the fields `tensorHor`, `tensorSq`, the constraints
  `F_⊙ := interchange` (`x`) and `F_U := unitInterchange` (`u`), and the axioms (4a)-(4c) as the
  fields `interchange_associator`, `interchange_rightUnitor`, `interchange_leftUnitor`. Every field
  of the double functor is a field of the class: the class was designed in the shapes of
  `Cattrace.DoubleFunctor`, so the functor is built by `exact`. **Direction:** `F_⊙ = x :
  (M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) → (M₁ ⊙ M₂) ⊗ (N₁ ⊙ N₂)` and `F_U = u : U_{A ⊗ B} → U_A ⊗ U_B` are
  Shulman's directions for the constraints of a double functor (`Functor.lean`, "Direction of the
  constraints"); Mathlib's pseudofunctor `H(⊗)` of `shulman_symmetric_4_1` has `mapComp = x⁻¹`,
  `mapId = u⁻¹`, so the node's "`F_⊙ := x`" and 5.1's "`χ = x⁻¹`" are the same data.
* **The strict tensor on `Dbl(K, D)`.** For double functors `F, G : K → D`, `F ⊗ G := ⊗ ∘ (F, G)`
  (`tensorObj`, the pairing `DoubleFunctor.pair` of `Prod.lean` followed by `tensorFunctor`) and,
  for transformations, `α ⊗ β := ⊗ ∘ (α, β)` (`tensorHom`, `Transformation.pair` whiskered with
  `tensorFunctor`). This is how the equations of the pseudomonoid are *stated*: in Lean, composition
  of double functors is associative and the projections of a pairing recover the factors only up to
  propositional equality (that is the node `lem_double_functor_constructions_axioms` (b), (c)), so
  the five functors of the pentagon written with the generic whiskerings
  `Transformation.whiskerLeft`/`whiskerRight` do not have definitionally equal endpoints and the
  pentagon would not typecheck as an equation in `DoubleFunctor.category`. With the associator,
  unitors and braiding taken as **families natural in the functors** — `assoc F G H :
  (F ⊗ G) ⊗ H ⇒ F ⊗ (G ⊗ H)`, `leftUnitor F : c_I ⊗ F ⇒ F`, `rightUnitor F : F ⊗ c_I ⇒ F`,
  `braiding F G : F ⊗ G ⇒ G ⊗ F`, with `c_I = DoubleFunctor.const K I` the constant functor at the
  unit — every side of every axiom is a composite in `DoubleFunctor.category` between the same
  bracketings of `F ⊗ G ⊗ H ⊗ K`, on the nose, and the axioms are the Mac Lane, Kelly, Joyal–Street
  equations in `Dbl(K, D)` for all `K` at once.
* **(b), (c), (d)** The node's `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)`, `l : ⊗ ∘ (I, 1) ⇒ 1`,
  `r : ⊗ ∘ (1, I) ⇒ 1`, `s : ⊗ ⇒ ⊗ ∘ τ` are the instances of the families at the projections:
  `associatorTrans := assoc π₁ π₂ π₃` on `D × D × D = D × (D × D)` (Lean's bracketing; Mathlib's
  `leftAssocTensor`/`rightAssocTensor` use it too), where `⊗ ∘ (⊗ × 1) = (π₁ ⊗ π₂) ⊗ π₃ =
  ⊗ ∘ (⊗ ∘ (π₁, π₂), π₃)` and `⊗ ∘ (1 × ⊗) = π₁ ⊗ (π₂ ⊗ π₃) = ⊗ ∘ (π₁, ⊗ ∘ (π₂, π₃))`, the
  formulas of the node `def_double_functor_constructions` (5) for `⊗ × 1` and `1 × ⊗` on the
  triple product; `leftUnitorTrans := leftUnitor (DoubleFunctor.id D₀)` on `⊗ ∘ (c_I, 1)`;
  `rightUnitorTrans`; and `braidingTrans : tensorFunctor ⇒ tensorSwap` with
  `tensorSwap = π₂ ⊗ π₁ = ⊗ ∘ τ`, `τ = (π₂, π₁)` ((5) again), written out so that its source is
  `tensorFunctor` itself (the family gives `π₁ ⊗ π₂ ⇒ π₂ ⊗ π₁`, whose source equals `⊗` only by
  `(π₁, π₂) = 1`). Their 0-components are the constraints of `D₀`, their 1-cell components the
  constraint squares of `D₁` (`tensorAssociator`, `tensorLeftUnitor`, `tensorRightUnitor`,
  `tensorBraiding`), (T1) is (5a), (6a), (6c), (9a), (T2) is (5b), (6b), (6d), (9b), and the
  naturality in squares is that of the constraint squares. **Invertibility** is componentwise, by
  `Transformation.isoOfComponents` (node `lem_double_transformation_iso_of_components`):
  `assocIso F G H : (F ⊗ G) ⊗ H ≅ F ⊗ (G ⊗ H)` etc. in `DoubleFunctor.category`.
* **(e)** The pseudomonoid axioms as equations of transformations: `pentagon`, `triangle`, the two
  unit laws `leftUnitor_tensor`, `rightUnitor_tensor` (Stay's three triangles, the equations whose
  2-cell fillers are `λ`, `μ`, `ρ`), `hexagon_forward`, `hexagon_reverse`, `symmetry`. Each is
  checked componentwise (`Transformation.ext`): on 0-components it is the axiom of the monoidal
  (braided, symmetric) category `D₀` (Mathlib's `pentagon`, `triangle`, `leftUnitor_tensor_hom`,
  `rightUnitor_tensor_hom`, `hexagon_forward`, `hexagon_reverse`, `symmetry`), on 1-cell components
  the axiom of `D₁` (the fields `tensor_pentagon`, `tensor_triangle`, `tensor_hexagon_forward`,
  `tensor_hexagon_reverse`, `tensor_symmetry`, and for the two unit laws the theorems
  `tensorLeftUnitor_tensor`, `tensorRightUnitor_tensor`, Kelly's derivation of the unit laws from
  the pentagon and the triangle in `D₁`: the node `lem_monoidal_double_category_unit_laws`, whose two
  theorems are proved in the section "Kelly" (Mathlib's proofs transcribed to witnessed squares,
  with private cancellation lemmas for invertible squares), which depends on `Monoidal.lean` alone
  and can be cut into a module of its own).
* **(f)** The functors `⊗ ∘ (⊗ × 1)`, `⊗ ∘ (1 × ⊗)`, `⊗ ∘ (I, 1)`, `⊗ ∘ (1, I)`, `⊗ ∘ τ` are double
  functors because they are composites and pairings of double functors (`DoubleFunctor.comp`,
  `pair`, `fst`, `snd`, `const` of `Functor.lean` and `Prod.lean`): `tensorLeftAssoc`,
  `tensorRightAssoc`, `tensorUnitLeft`, `tensorUnitRight`, `tensorSwap`.

## Conventions

Those of `Basic.lean`: `⊙` and `vcomp` diagrammatic, every equation in one type `Sq h k M N` with the
boundary witnesses of `vcomp`; `α ≫ β` in `DoubleFunctor.category` is `Transformation.vcomp α β`
(`α` then `β`), so the pseudomonoid equations read in diagrammatic order. The boundary-general forms
`tensorAssociator_naturality'` etc. (any witnesses, by `subst`) are the analogues of
`DoubleFunctor.mapSq_vcomp'`. Universes: `D₀` in `u, v, v', w` as in `Monoidal.lean`; the source
`K₀` of the families in `u₁, v₁, v₁', w₁`.
-/

universe w v' v u w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

/-! ### The pairing of transformations -/

namespace DoubleCategory.Transformation

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
  {D₀ : Type u₂} [Category.{v₂} D₀] [DoubleCategory.{w₂, v₂'} D₀]
  {E₀ : Type u₃} [Category.{v₃} E₀] [DoubleCategory.{w₃, v₃'} E₀]

/-- The pairing `(α, β) : (F, F') ⇒ (G, G')` of transformations `α : F ⇒ G : K → D` and
`β : F' ⇒ G' : K → E`, between the pairings `DoubleFunctor.pair` (Shulman line 346: `Dbl` has
products, `D × E` of `def_double_category_prod`): components `(α_X, β_X)`, squares `(α_M, β_M)`;
every axiom is the pair of the axioms of `α` and `β`, the operations of `D × E` being componentwise
(the analogue of Mathlib's `NatTrans.prod'`). -/
def pair {F G : DoubleFunctor K₀ D₀} {F' G' : DoubleFunctor K₀ E₀} (α : Transformation F G)
    (β : Transformation F' G') :
    Transformation (DoubleFunctor.pair F F') (DoubleFunctor.pair G G') where
  app X := (α.app X, β.app X)
  naturality _ _ f := Prod.ext (α.naturality f) (β.naturality f)
  sq M := (α.sq M, β.sq M)
  sq_naturality γ := Prod.ext (α.sq_naturality γ) (β.sq_naturality γ)
  sq_hcomp M N := Prod.ext (α.sq_hcomp M N) (β.sq_hcomp M N)
  sq_unit A := Prod.ext (α.sq_unit A) (β.sq_unit A)

@[simp] theorem pair_app {F G : DoubleFunctor K₀ D₀} {F' G' : DoubleFunctor K₀ E₀}
    (α : Transformation F G) (β : Transformation F' G') (X : K₀) :
    (pair α β).app X = (α.app X, β.app X) := rfl

@[simp] theorem pair_sq {F G : DoubleFunctor K₀ D₀} {F' G' : DoubleFunctor K₀ E₀}
    (α : Transformation F G) (β : Transformation F' G') {X Y : K₀} (M : Hor X Y) :
    (pair α β).sq M = (α.sq M, β.sq M) := rfl

end DoubleCategory.Transformation

namespace MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

/-! ### (a) `⊗` as a double functor `D × D → D` -/

variable (D₀) in
/-- **(a)** The tensor product `⊗ : D × D → D` of a monoidal double category as a (pseudo) double
functor on the product double category (Shulman, Definition 2.9, line 357, "a functor
`⊗ : D × D → D`"; the node's part (a)): `F₀ = ⊗ : D₀ × D₀ ⥤ D₀` (Mathlib's
`MonoidalCategory.tensor`), `F₁` the tensor `tensorHor`, `tensorSq` of horizontal 1-cells and
squares (functorial by `tensorSq_id`, `tensorSq_vcomp`), the constraints `F_⊙ = x =
interchange : (M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) ≅ (M₁ ⊙ M₂) ⊗ (N₁ ⊙ N₂)` and `F_U = u = unitInterchange :
U_{A ⊗ B} ≅ U_A ⊗ U_B` of item (4), natural by `interchange_naturality`,
`unitInterchange_naturality`, and the three axioms of a double functor the three diagrams (4a)
`interchange_associator`, (4b) `interchange_rightUnitor`, (4c) `interchange_leftUnitor`. Every
field is a field of `MonoidalDoubleCategory` at the components of the pairs (the class was
designed in the shapes of `DoubleFunctor`); the boundary witnesses agree by proof irrelevance. -/
def tensorFunctor : DoubleFunctor (D₀ × D₀) D₀ where
  toFunctor := MonoidalCategory.tensor D₀
  mapHor M := M.1 ⊗ₕ M.2
  mapSq α _ _ hf hg := tensorSq α.1 α.2 hf hg
  mapSq_id M := tensorSq_id M.1 M.2
  mapSq_vcomp α β hf hg _ _ h k := by
    exact tensorSq_vcomp α.1 β.1 α.2 β.2 _ _ _ _ h k _ _
  mapUnit A := unitInterchange A.1 A.2
  mapHcomp M N := interchange M.1 M.2 N.1 N.2
  mapUnit_naturality f := unitInterchange_naturality f.1 f.2
  mapHcomp_naturality α β := interchange_naturality α.1 β.1 α.2 β.2
  map_associator M N P := interchange_associator M.1 M.2 N.1 N.2 P.1 P.2
  map_leftUnitor M := interchange_leftUnitor M.1 M.2
  map_rightUnitor M := interchange_rightUnitor M.1 M.2

@[simp] theorem tensorFunctor_obj (A : D₀ × D₀) : (tensorFunctor D₀).obj A = A.1 ⊗ A.2 := rfl
@[simp] theorem tensorFunctor_map {A B : D₀ × D₀} (f : A ⟶ B) :
    (tensorFunctor D₀).map f = f.1 ⊗ₘ f.2 := rfl
@[simp] theorem tensorFunctor_mapHor {A B : D₀ × D₀} (M : Hor A B) :
    (tensorFunctor D₀).mapHor M = M.1 ⊗ₕ M.2 := rfl
/-- `⊗` on a square of `D × D`, at any boundary: the tensor of the two squares. -/
@[simp] theorem tensorFunctor_mapSq {A B C D : D₀ × D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B}
    {N : Hor C D} (α : Sq f g M N) {h : A.1 ⊗ A.2 ⟶ C.1 ⊗ C.2} {k : B.1 ⊗ B.2 ⟶ D.1 ⊗ D.2}
    (hf : (tensorFunctor D₀).map f = h) (hg : (tensorFunctor D₀).map g = k) :
    (tensorFunctor D₀).mapSq α hf hg = tensorSq α.1 α.2 hf hg := rfl
/-- `⊗` on a globular square of `D × D` is the tensor `tensorG` of the two globular squares (the
shape G1's `shulman_symmetric_3_19` applies `Companion.map_theta` to). -/
@[simp] theorem tensorFunctor_mapG {A B : D₀ × D₀} {M N : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) :
    (tensorFunctor D₀).mapG α = tensorG α.1 α.2 := rfl
@[simp] theorem tensorFunctor_mapUnit (A : D₀ × D₀) :
    (tensorFunctor D₀).mapUnit A = unitInterchange A.1 A.2 := rfl
@[simp] theorem tensorFunctor_mapHcomp {A B C : D₀ × D₀} (M : Hor A B) (N : Hor B C) :
    (tensorFunctor D₀).mapHcomp M N = interchange M.1 M.2 N.1 N.2 := rfl

/-! ### The strict tensor on `Dbl(K, D)` -/

section Tensor

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]

/-- `F ⊗ G := ⊗ ∘ (F, G) : K → D`, the tensor of two double functors `F, G : K → D` (Shulman's
`⊗ ∘ (F × G)` read through the pairing; the node's part (f): a composite of double functors). -/
def tensorObj (F G : DoubleFunctor K₀ D₀) : DoubleFunctor K₀ D₀ :=
  (DoubleFunctor.pair F G).comp (tensorFunctor D₀)

/-- `α ⊗ β := ⊗ ∘ (α, β) : F ⊗ F' ⇒ G ⊗ G'`, the tensor of two transformations (Shulman's
whiskering `⊗ ∘ (α × β)`, line 346). -/
def tensorHom {F G F' G' : DoubleFunctor K₀ D₀} (α : Transformation F G)
    (β : Transformation F' G') : tensorObj F F' ⟶ tensorObj G G' :=
  Transformation.whiskerRight (Transformation.pair α β) (tensorFunctor D₀)

variable (F G : DoubleFunctor K₀ D₀)

@[simp] theorem tensorObj_obj (X : K₀) : (tensorObj F G).obj X = F.obj X ⊗ G.obj X := rfl
@[simp] theorem tensorObj_map {X Y : K₀} (f : X ⟶ Y) :
    (tensorObj F G).map f = F.map f ⊗ₘ G.map f := rfl
@[simp] theorem tensorObj_mapHor {X Y : K₀} (M : Hor X Y) :
    (tensorObj F G).mapHor M = F.mapHor M ⊗ₕ G.mapHor M := rfl
/-- `(F ⊗ G)(γ) = F γ ⊗ G γ`, at any boundary. -/
@[simp] theorem tensorObj_mapSq {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y} {N : Hor Z W}
    (γ : Sq f g M N) {h : F.obj X ⊗ G.obj X ⟶ F.obj Z ⊗ G.obj Z}
    {k : F.obj Y ⊗ G.obj Y ⟶ F.obj W ⊗ G.obj W}
    (hf : (tensorObj F G).map f = h) (hg : (tensorObj F G).map g = k) :
    (tensorObj F G).mapSq γ hf hg = tensorSq (F.mapSq γ rfl rfl) (G.mapSq γ rfl rfl) hf hg := rfl
/-- `(F ⊗ G)_U = u then (F_U ⊗ G_U)` (the composite's constraint, `DoubleFunctor.comp`). -/
theorem tensorObj_mapUnit_hom (X : K₀) :
    ((tensorObj F G).mapUnit X).hom =
      gcomp (unitInterchange (F.obj X) (G.obj X)).hom
        (tensorG (F.mapUnit X).hom (G.mapUnit X).hom) := rfl
/-- `(F ⊗ G)_⊙ = x then (F_⊙ ⊗ G_⊙)`. -/
theorem tensorObj_mapHcomp_hom {X Y Z : K₀} (M : Hor X Y) (N : Hor Y Z) :
    ((tensorObj F G).mapHcomp M N).hom =
      gcomp (interchange (F.mapHor M) (G.mapHor M) (F.mapHor N) (G.mapHor N)).hom
        (tensorG (F.mapHcomp M N).hom (G.mapHcomp M N).hom) := rfl

variable {F G}

@[simp] theorem tensorHom_app {F' G' : DoubleFunctor K₀ D₀} (α : Transformation F G)
    (β : Transformation F' G') (X : K₀) : (tensorHom α β).app X = α.app X ⊗ₘ β.app X := rfl
@[simp] theorem tensorHom_sq {F' G' : DoubleFunctor K₀ D₀} (α : Transformation F G)
    (β : Transformation F' G') {X Y : K₀} (M : Hor X Y) :
    (tensorHom α β).sq M = tensorSq (α.sq M) (β.sq M) rfl rfl := rfl

end Tensor

/-! ### Boundary-general forms of the naturalities and of the functoriality of `⊗` -/

section Helpers

variable {A B C D E F A' B' C' D' E' F' : D₀}

/-- `tensorAssociator_naturality` at arbitrary boundary witnesses (by `subst`). -/
theorem tensorAssociator_naturality' {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {f'' : E ⟶ E'} {g'' : F ⟶ F'} {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'}
    {P : Hor E F} {P' : Hor E' F'} (α : Sq f g M M') (β : Sq f' g' N N') (γ : Sq f'' g'' P P')
    {a : A ⊗ C ⟶ A' ⊗ C'} {b : B ⊗ D ⟶ B' ⊗ D'} {c : (A ⊗ C) ⊗ E ⟶ (A' ⊗ C') ⊗ E'}
    {d : (B ⊗ D) ⊗ F ⟶ (B' ⊗ D') ⊗ F'} {a' : C ⊗ E ⟶ C' ⊗ E'} {b' : D ⊗ F ⟶ D' ⊗ F'}
    {c' : A ⊗ (C ⊗ E) ⟶ A' ⊗ (C' ⊗ E')} {d' : B ⊗ (D ⊗ F) ⟶ B' ⊗ (D' ⊗ F')}
    (h₁ : f ⊗ₘ f' = a) (k₁ : g ⊗ₘ g' = b) (h₂ : a ⊗ₘ f'' = c) (k₂ : b ⊗ₘ g'' = d)
    (h₃ : f' ⊗ₘ f'' = a') (k₃ : g' ⊗ₘ g'' = b') (h₄ : f ⊗ₘ a' = c') (k₄ : g ⊗ₘ b' = d')
    {h : (A ⊗ C) ⊗ E ⟶ A' ⊗ (C' ⊗ E')} {k : (B ⊗ D) ⊗ F ⟶ B' ⊗ (D' ⊗ F')}
    (w₁ : c ≫ (α_ A' C' E').hom = h) (w₂ : d ≫ (α_ B' D' F').hom = k)
    (w₁' : (α_ A C E).hom ≫ c' = h) (w₂' : (α_ B D F).hom ≫ d' = k) :
    vcomp (tensorSq (tensorSq α β h₁ k₁) γ h₂ k₂) (tensorAssociator M' N' P').hom w₁ w₂ =
      vcomp (tensorAssociator M N P).hom (tensorSq α (tensorSq β γ h₃ k₃) h₄ k₄) w₁' w₂' := by
  subst h₁ k₁ h₂ k₂ h₃ k₃ h₄ k₄
  exact tensorAssociator_naturality α β γ w₁ w₂ w₁' w₂'

/-- `tensorLeftUnitor_naturality` at arbitrary boundary witnesses (by `subst`). -/
theorem tensorLeftUnitor_naturality' {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B} {M' : Hor A' B'}
    (α : Sq f g M M') {a : 𝟙_ D₀ ⊗ A ⟶ 𝟙_ D₀ ⊗ A'} {b : 𝟙_ D₀ ⊗ B ⟶ 𝟙_ D₀ ⊗ B'}
    (h₁ : 𝟙 (𝟙_ D₀) ⊗ₘ f = a) (k₁ : 𝟙 (𝟙_ D₀) ⊗ₘ g = b)
    {h : 𝟙_ D₀ ⊗ A ⟶ A'} {k : 𝟙_ D₀ ⊗ B ⟶ B'}
    (w₁ : a ≫ (λ_ A').hom = h) (w₂ : b ≫ (λ_ B').hom = k)
    (w₁' : (λ_ A).hom ≫ f = h) (w₂' : (λ_ B).hom ≫ g = k) :
    vcomp (tensorSq (idSq (unit (𝟙_ D₀))) α h₁ k₁) (tensorLeftUnitor M').hom w₁ w₂ =
      vcomp (tensorLeftUnitor M).hom α w₁' w₂' := by
  subst h₁ k₁
  exact tensorLeftUnitor_naturality α w₁ w₂ w₁' w₂'

/-- `tensorRightUnitor_naturality` at arbitrary boundary witnesses (by `subst`). -/
theorem tensorRightUnitor_naturality' {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B} {M' : Hor A' B'}
    (α : Sq f g M M') {a : A ⊗ 𝟙_ D₀ ⟶ A' ⊗ 𝟙_ D₀} {b : B ⊗ 𝟙_ D₀ ⟶ B' ⊗ 𝟙_ D₀}
    (h₁ : f ⊗ₘ 𝟙 (𝟙_ D₀) = a) (k₁ : g ⊗ₘ 𝟙 (𝟙_ D₀) = b)
    {h : A ⊗ 𝟙_ D₀ ⟶ A'} {k : B ⊗ 𝟙_ D₀ ⟶ B'}
    (w₁ : a ≫ (ρ_ A').hom = h) (w₂ : b ≫ (ρ_ B').hom = k)
    (w₁' : (ρ_ A).hom ≫ f = h) (w₂' : (ρ_ B).hom ≫ g = k) :
    vcomp (tensorSq α (idSq (unit (𝟙_ D₀))) h₁ k₁) (tensorRightUnitor M').hom w₁ w₂ =
      vcomp (tensorRightUnitor M).hom α w₁' w₂' := by
  subst h₁ k₁
  exact tensorRightUnitor_naturality α w₁ w₂ w₁' w₂'

/-- `(α then α') ⊗ β = (α ⊗ 1) then (α' ⊗ β)` on globular squares. -/
theorem tensorG_gcomp_left {M M' M'' : Hor A B} {N N' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (α' : Sq (𝟙 A) (𝟙 B) M' M'') (β : Sq (𝟙 C) (𝟙 D) N N') :
    tensorG (gcomp α α') β = gcomp (tensorG α (idSq N)) (tensorG α' β) := by
  conv_lhs => rw [← DoubleCategory.id_gcomp β]
  exact tensorG_gcomp α α' (idSq N) β

/-- `α ⊗ (β then β') = (1 ⊗ β) then (α ⊗ β')` on globular squares. -/
theorem tensorG_gcomp_right {M M' : Hor A B} {N N' N'' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (β : Sq (𝟙 C) (𝟙 D) N N') (β' : Sq (𝟙 C) (𝟙 D) N' N'') :
    tensorG α (gcomp β β') = gcomp (tensorG (idSq M) β) (tensorG α β') := by
  conv_lhs => rw [← DoubleCategory.id_gcomp α]
  exact tensorG_gcomp (idSq M) α β β'

/-- Naturality of `a_⊗` in globular squares, over the boundary `(α_).hom`. -/
theorem tensorG_assoc_naturality {M M' : Hor A B} {N N' : Hor C D} {P P' : Hor E F}
    (α : Sq (𝟙 A) (𝟙 B) M M') (β : Sq (𝟙 C) (𝟙 D) N N') (γ : Sq (𝟙 E) (𝟙 F) P P')
    {h : (A ⊗ C) ⊗ E ⟶ A ⊗ (C ⊗ E)} {k : (B ⊗ D) ⊗ F ⟶ B ⊗ (D ⊗ F)}
    (w₁ : 𝟙 ((A ⊗ C) ⊗ E) ≫ (α_ A C E).hom = h) (w₂ : 𝟙 ((B ⊗ D) ⊗ F) ≫ (α_ B D F).hom = k)
    (w₁' : (α_ A C E).hom ≫ 𝟙 (A ⊗ (C ⊗ E)) = h) (w₂' : (α_ B D F).hom ≫ 𝟙 (B ⊗ (D ⊗ F)) = k) :
    vcomp (tensorG (tensorG α β) γ) (tensorAssociator M' N' P').hom w₁ w₂ =
      vcomp (tensorAssociator M N P).hom (tensorG α (tensorG β γ)) w₁' w₂' :=
  tensorAssociator_naturality' α β γ _ _ _ _ _ _ _ _ w₁ w₂ w₁' w₂'

/-- Naturality of `l_⊗` in globular squares, over `(λ_).hom`. -/
theorem tensorG_leftUnitor_naturality {M M' : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M M')
    {h : 𝟙_ D₀ ⊗ A ⟶ A} {k : 𝟙_ D₀ ⊗ B ⟶ B}
    (w₁ : 𝟙 (𝟙_ D₀ ⊗ A) ≫ (λ_ A).hom = h) (w₂ : 𝟙 (𝟙_ D₀ ⊗ B) ≫ (λ_ B).hom = k)
    (w₁' : (λ_ A).hom ≫ 𝟙 A = h) (w₂' : (λ_ B).hom ≫ 𝟙 B = k) :
    vcomp (tensorG (idSq (unit (𝟙_ D₀))) α) (tensorLeftUnitor M').hom w₁ w₂ =
      vcomp (tensorLeftUnitor M).hom α w₁' w₂' :=
  tensorLeftUnitor_naturality' α _ _ w₁ w₂ w₁' w₂'

/-- Naturality of `r_⊗` in globular squares, over `(ρ_).hom`. -/
theorem tensorG_rightUnitor_naturality {M M' : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M M')
    {h : A ⊗ 𝟙_ D₀ ⟶ A} {k : B ⊗ 𝟙_ D₀ ⟶ B}
    (w₁ : 𝟙 (A ⊗ 𝟙_ D₀) ≫ (ρ_ A).hom = h) (w₂ : 𝟙 (B ⊗ 𝟙_ D₀) ≫ (ρ_ B).hom = k)
    (w₁' : (ρ_ A).hom ≫ 𝟙 A = h) (w₂' : (ρ_ B).hom ≫ 𝟙 B = k) :
    vcomp (tensorG α (idSq (unit (𝟙_ D₀)))) (tensorRightUnitor M').hom w₁ w₂ =
      vcomp (tensorRightUnitor M).hom α w₁' w₂' :=
  tensorRightUnitor_naturality' α _ _ w₁ w₂ w₁' w₂'

/-- `α ⊗ β = (α ⊗ 1) then (1 ⊗ β)` on globular squares. -/
theorem tensorG_eq_gcomp_left_right {M M' : Hor A B} {N N' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (β : Sq (𝟙 C) (𝟙 D) N N') :
    tensorG α β = gcomp (tensorG α (idSq N)) (tensorG (idSq M') β) := by
  rw [← tensorG_gcomp, DoubleCategory.gcomp_id, DoubleCategory.id_gcomp]

/-- `α ⊗ β = (1 ⊗ β) then (α ⊗ 1)` on globular squares. -/
theorem tensorG_eq_gcomp_right_left {M M' : Hor A B} {N N' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (β : Sq (𝟙 C) (𝟙 D) N N') :
    tensorG α β = gcomp (tensorG (idSq M) β) (tensorG α (idSq N')) := by
  rw [← tensorG_gcomp, DoubleCategory.gcomp_id, DoubleCategory.id_gcomp]

/-- (6c) with the tensor of globular squares written as `tensorG`. -/
theorem tensorLeftUnitor_interchange_G (M : Hor A B) (N : Hor B C) :
    vcomp (gcomp (interchange (unit (𝟙_ D₀)) M (unit (𝟙_ D₀)) N).hom
          (tensorG (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom (idSq (M ⊙ N))))
        (tensorLeftUnitor (M ⊙ N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (tensorLeftUnitor M).hom (tensorLeftUnitor N).hom :=
  tensorLeftUnitor_interchange M N

/-- (6a) with `tensorG`. -/
theorem tensorRightUnitor_interchange_G (M : Hor A B) (N : Hor B C) :
    vcomp (gcomp (interchange M (unit (𝟙_ D₀)) N (unit (𝟙_ D₀))).hom
          (tensorG (idSq (M ⊙ N)) (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom))
        (tensorRightUnitor (M ⊙ N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (tensorRightUnitor M).hom (tensorRightUnitor N).hom :=
  tensorRightUnitor_interchange M N

end Helpers

section HelpersAssoc

variable {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : D₀}

/-- (5a) with `tensorG`. -/
theorem tensorAssociator_interchange_G (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (P₁ : Hor C₁ C₂)
    (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) (P₂ : Hor C₂ C₃) :
    vcomp (gcomp (interchange (M₁ ⊗ₕ N₁) P₁ (M₂ ⊗ₕ N₂) P₂).hom
          (tensorG (interchange M₁ N₁ M₂ N₂).hom (idSq (P₁ ⊙ P₂))))
        (tensorAssociator (M₁ ⊙ M₂) (N₁ ⊙ N₂) (P₁ ⊙ P₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorAssociator M₁ N₁ P₁).hom (tensorAssociator M₂ N₂ P₂).hom)
        (gcomp (interchange M₁ (N₁ ⊗ₕ P₁) M₂ (N₂ ⊗ₕ P₂)).hom
          (tensorG (idSq (M₁ ⊙ M₂)) (interchange N₁ P₁ N₂ P₂).hom))
        (Category.comp_id _) (Category.comp_id _) :=
  tensorAssociator_interchange M₁ N₁ P₁ M₂ N₂ P₂

/-- (5b) with `tensorG`. -/
theorem tensorAssociator_unitInterchange_G (A B C : D₀) :
    vcomp (gcomp (unitInterchange (A ⊗ B) C).hom
          (tensorG (unitInterchange A B).hom (idSq (unit C))))
        (tensorAssociator (unit A) (unit B) (unit C)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (α_ A B C).hom)
        (gcomp (unitInterchange A (B ⊗ C)).hom
          (tensorG (idSq (unit A)) (unitInterchange B C).hom))
        (Category.comp_id _) (Category.comp_id _) :=
  tensorAssociator_unitInterchange A B C

/-- The (T1) computation for the associator `a_{F,G,H}`, with the constraints `F_⊙ = φ`, `G_⊙ = ψ`,
`H_⊙ = χ` of the three functors opaque (module docstring of `assoc_sq_hcomp`). -/
theorem assoc_sq_hcomp_aux (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (P₁ : Hor C₁ C₂)
    (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) (P₂ : Hor C₂ C₃)
    {M₁₂ : Hor A₁ A₃} {N₁₂ : Hor B₁ B₃} {P₁₂ : Hor C₁ C₃}
    (φ : Sq (𝟙 A₁) (𝟙 A₃) (M₁ ⊙ M₂) M₁₂) (ψ : Sq (𝟙 B₁) (𝟙 B₃) (N₁ ⊙ N₂) N₁₂)
    (χ : Sq (𝟙 C₁) (𝟙 C₃) (P₁ ⊙ P₂) P₁₂) :
    vcomp (gcomp (interchange (M₁ ⊗ₕ N₁) P₁ (M₂ ⊗ₕ N₂) P₂).hom
          (tensorG (gcomp (interchange M₁ N₁ M₂ N₂).hom (tensorG φ ψ)) χ))
        (tensorAssociator M₁₂ N₁₂ P₁₂).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorAssociator M₁ N₁ P₁).hom (tensorAssociator M₂ N₂ P₂).hom)
        (gcomp (interchange M₁ (N₁ ⊗ₕ P₁) M₂ (N₂ ⊗ₕ P₂)).hom
          (tensorG φ (gcomp (interchange N₁ P₁ N₂ P₂).hom (tensorG ψ χ))))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [tensorG_gcomp_left, tensorG_gcomp_right, ← DoubleCategory.gcomp_assoc,
    ← DoubleCategory.gcomp_assoc, DoubleCategory.gcomp_vcomp, DoubleCategory.vcomp_gcomp,
    tensorG_assoc_naturality φ ψ χ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorAssociator_interchange_G]

/-- The (T2) computation for the associator, with `F_U = φ`, `G_U = ψ`, `H_U = χ` opaque. -/
theorem assoc_sq_unit_aux (A B C : D₀) {UA : Hor A A} {UB : Hor B B} {UC : Hor C C}
    (φ : Sq (𝟙 A) (𝟙 A) (unit A) UA) (ψ : Sq (𝟙 B) (𝟙 B) (unit B) UB)
    (χ : Sq (𝟙 C) (𝟙 C) (unit C) UC) :
    vcomp (gcomp (unitInterchange (A ⊗ B) C).hom
          (tensorG (gcomp (unitInterchange A B).hom (tensorG φ ψ)) χ))
        (tensorAssociator UA UB UC).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (α_ A B C).hom)
        (gcomp (unitInterchange A (B ⊗ C)).hom
          (tensorG φ (gcomp (unitInterchange B C).hom (tensorG ψ χ))))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [tensorG_gcomp_left, tensorG_gcomp_right, ← DoubleCategory.gcomp_assoc,
    ← DoubleCategory.gcomp_assoc, DoubleCategory.gcomp_vcomp, DoubleCategory.vcomp_gcomp,
    tensorG_assoc_naturality φ ψ χ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorAssociator_unitInterchange_G]

/-- The (T1) computation for the left unitor `l_F : c_I ⊗ F ⇒ F`, with `F_⊙ = φ` opaque:
`x then (l_{U_I} ⊗ φ) then l_⊗ = (l_⊗ ⊙ l_⊗) then φ`, by `l_{U_I} ⊗ φ = (l_{U_I} ⊗ 1) then (1 ⊗ φ)`,
the naturality of `l_⊗` and (6c). -/
theorem leftUnitor_sq_hcomp_aux {A B C : D₀} (M : Hor A B) (N : Hor B C) {MN : Hor A C}
    (φ : Sq (𝟙 A) (𝟙 C) (M ⊙ N) MN) :
    vcomp (gcomp (interchange (unit (𝟙_ D₀)) M (unit (𝟙_ D₀)) N).hom
          (tensorG (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom φ))
        (tensorLeftUnitor MN).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorLeftUnitor M).hom (tensorLeftUnitor N).hom) φ
        (Category.comp_id _) (Category.comp_id _) := by
  rw [tensorG_eq_gcomp_left_right (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom φ,
    ← DoubleCategory.gcomp_assoc, DoubleCategory.gcomp_vcomp,
    tensorG_leftUnitor_naturality φ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorLeftUnitor_interchange_G]

/-- The (T2) computation for the left unitor, with `F_U = φ` opaque: `u then (1 ⊗ φ) then l_⊗ =
U_λ then φ`, by the naturality of `l_⊗` and (6d). -/
theorem leftUnitor_sq_unit_aux {A : D₀} {UA : Hor A A} (φ : Sq (𝟙 A) (𝟙 A) (unit A) UA) :
    vcomp (gcomp (unitInterchange (𝟙_ D₀) A).hom (tensorG (idSq (unit (𝟙_ D₀))) φ))
        (tensorLeftUnitor UA).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (λ_ A).hom) φ (Category.comp_id _) (Category.comp_id _) := by
  rw [DoubleCategory.gcomp_vcomp,
    tensorG_leftUnitor_naturality φ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorLeftUnitor_unitInterchange]

/-- The (T1) computation for the right unitor `r_F : F ⊗ c_I ⇒ F` (the mirror of
`leftUnitor_sq_hcomp_aux`, with (6a)). -/
theorem rightUnitor_sq_hcomp_aux {A B C : D₀} (M : Hor A B) (N : Hor B C) {MN : Hor A C}
    (φ : Sq (𝟙 A) (𝟙 C) (M ⊙ N) MN) :
    vcomp (gcomp (interchange M (unit (𝟙_ D₀)) N (unit (𝟙_ D₀))).hom
          (tensorG φ (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom))
        (tensorRightUnitor MN).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorRightUnitor M).hom (tensorRightUnitor N).hom) φ
        (Category.comp_id _) (Category.comp_id _) := by
  rw [tensorG_eq_gcomp_right_left φ (DoubleCategory.leftUnitor (unit (𝟙_ D₀))).hom,
    ← DoubleCategory.gcomp_assoc, DoubleCategory.gcomp_vcomp,
    tensorG_rightUnitor_naturality φ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorRightUnitor_interchange_G]

/-- The (T2) computation for the right unitor (with (6b)). -/
theorem rightUnitor_sq_unit_aux {A : D₀} {UA : Hor A A} (φ : Sq (𝟙 A) (𝟙 A) (unit A) UA) :
    vcomp (gcomp (unitInterchange A (𝟙_ D₀)).hom (tensorG φ (idSq (unit (𝟙_ D₀)))))
        (tensorRightUnitor UA).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (ρ_ A).hom) φ (Category.comp_id _) (Category.comp_id _) := by
  rw [DoubleCategory.gcomp_vcomp,
    tensorG_rightUnitor_naturality φ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorRightUnitor_unitInterchange]

end HelpersAssoc


/-! ### (b) The associator -/

section Associator

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
variable (F G H : DoubleFunctor K₀ D₀)

/-- The 0-components `α_{F X, G X, H X}` of the associator `a_{F,G,H}` are natural in vertical
1-morphisms: the naturality of `α_` in `D₀` at `(F f, G f, H f)`. -/
theorem assoc_naturality {X Y : K₀} (f : X ⟶ Y) :
    (tensorObj (tensorObj F G) H).map f ≫ (α_ (F.obj Y) (G.obj Y) (H.obj Y)).hom =
      (α_ (F.obj X) (G.obj X) (H.obj X)).hom ≫ (tensorObj F (tensorObj G H)).map f :=
  MonoidalCategory.associator_naturality (F.map f) (G.map f) (H.map f)

/-- The squares `a_{F M, G M, H M}` of the associator are natural in squares: the naturality of
`a_⊗` in `D₁` (`tensorAssociator_naturality`) at `(F γ, G γ, H γ)`, with the boundary witnesses of
`assoc_naturality`. -/
theorem assoc_sq_naturality {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y} {N : Hor Z W}
    (γ : Sq f g M N) :
    vcomp ((tensorObj (tensorObj F G) H).mapSq γ rfl rfl)
        (tensorAssociator (F.mapHor N) (G.mapHor N) (H.mapHor N)).hom
        (assoc_naturality F G H f) (assoc_naturality F G H g) =
      vcomp (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom
        ((tensorObj F (tensorObj G H)).mapSq γ rfl rfl) rfl rfl :=
  tensorAssociator_naturality (F.mapSq γ rfl rfl) (G.mapSq γ rfl rfl) (H.mapSq γ rfl rfl) _ _ rfl rfl

/-- (T1) for the associator `a_{F,G,H} : (F ⊗ G) ⊗ H ⇒ F ⊗ (G ⊗ H)`: `((F ⊗ G) ⊗ H)_⊙ then a =
(a ⊙ a) then (F ⊗ (G ⊗ H))_⊙`. Proof: `((F ⊗ G) ⊗ H)_⊙ = x then ((x then (F_⊙ ⊗ G_⊙)) ⊗ H_⊙) =
x then (x ⊗ 1) then ((F_⊙ ⊗ G_⊙) ⊗ H_⊙)` (functoriality of `⊗` on squares); `a_⊗` is natural, so
`((F_⊙ ⊗ G_⊙) ⊗ H_⊙) then a = a then (F_⊙ ⊗ (G_⊙ ⊗ H_⊙))`; then (5a)
(`tensorAssociator_interchange`) turns `x then (x ⊗ 1) then a` into `(a ⊙ a) then x then (1 ⊗ x)`,
and `x then (1 ⊗ x) then (F_⊙ ⊗ (G_⊙ ⊗ H_⊙)) = x then (F_⊙ ⊗ (x then (G_⊙ ⊗ H_⊙))) =
(F ⊗ (G ⊗ H))_⊙` by functoriality again. -/
theorem assoc_sq_hcomp {X Y Z : K₀} (M : Hor X Y) (N : Hor Y Z) :
    vcomp ((tensorObj (tensorObj F G) H).mapHcomp M N).hom
        (tensorAssociator (F.mapHor (M ⊙ N)) (G.mapHor (M ⊙ N)) (H.mapHor (M ⊙ N))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom
          (tensorAssociator (F.mapHor N) (G.mapHor N) (H.mapHor N)).hom)
        ((tensorObj F (tensorObj G H)).mapHcomp M N).hom
        (Category.comp_id _) (Category.comp_id _) :=
  assoc_sq_hcomp_aux (F.mapHor M) (G.mapHor M) (H.mapHor M) (F.mapHor N) (G.mapHor N) (H.mapHor N)
    (F.mapHcomp M N).hom (G.mapHcomp M N).hom (H.mapHcomp M N).hom

/-- (T2) for the associator: `((F ⊗ G) ⊗ H)_U then a = U_{α_} then (F ⊗ (G ⊗ H))_U`. Proof: as
for (T1) with `u` for `x`, `F_U` for `F_⊙`, and (5b) (`tensorAssociator_unitInterchange`) for
(5a). -/
theorem assoc_sq_unit (X : K₀) :
    vcomp ((tensorObj (tensorObj F G) H).mapUnit X).hom
        (tensorAssociator (F.mapHor (unit X)) (G.mapHor (unit X)) (H.mapHor (unit X))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (α_ (F.obj X) (G.obj X) (H.obj X)).hom)
        ((tensorObj F (tensorObj G H)).mapUnit X).hom
        (Category.comp_id _) (Category.comp_id _) :=
  assoc_sq_unit_aux (F.obj X) (G.obj X) (H.obj X) (F.mapUnit X).hom (G.mapUnit X).hom
    (H.mapUnit X).hom

/-- **(b)** The associator `a_{F,G,H} : (F ⊗ G) ⊗ H ⇒ F ⊗ (G ⊗ H)` of the pseudomonoid, as a family
natural in the double functors `F, G, H : K → D` (module docstring): 0-components the associators
`α_ (F X) (G X) (H X)` of `D₀`, 1-cell components the associator squares `a_⊗ = tensorAssociator
(F M) (G M) (H M)` of `D₁` (over them, item (3)); natural in vertical 1-morphisms and in squares
(`assoc_naturality`, `assoc_sq_naturality`), with (T1) `assoc_sq_hcomp` (from (5a)) and (T2)
`assoc_sq_unit` (from (5b)). The node's `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)` is `associatorTrans`, the
instance at the three projections of `D × D × D`. -/
def assoc : tensorObj (tensorObj F G) H ⟶ tensorObj F (tensorObj G H) where
  app X := (α_ (F.obj X) (G.obj X) (H.obj X)).hom
  naturality _ _ f := assoc_naturality F G H f
  sq M := (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom
  sq_naturality γ := assoc_sq_naturality F G H γ
  sq_hcomp M N := assoc_sq_hcomp F G H M N
  sq_unit X := assoc_sq_unit F G H X

@[simp] theorem assoc_app (X : K₀) : (assoc F G H).app X = (α_ (F.obj X) (G.obj X) (H.obj X)).hom :=
  rfl
@[simp] theorem assoc_sq {X Y : K₀} (M : Hor X Y) :
    (assoc F G H).sq M = (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom := rfl

end Associator

/-! ### (c) The unitors -/

section Unitors

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]

/-- The constant double functor at the unit object `I = 𝟙_ D₀`, Shulman's `I : * → D` composed with
the unique functor `K → *` (`DoubleFunctor.const`; node `def_double_functor_constructions` (6)). -/
abbrev unitFunctor : DoubleFunctor K₀ D₀ := DoubleFunctor.const K₀ (𝟙_ D₀)

/-- The constant functor on a square, at the literal boundary, is the identity square of `U_I`. -/
theorem const_mapSq_rfl {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] (I : E₀)
    {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y} {N : Hor Z W} (γ : Sq f g M N) :
    (DoubleFunctor.const K₀ I).mapSq γ rfl rfl = idSq (unit I) :=
  DoubleCategory.vcomp_id _

variable (F : DoubleFunctor K₀ D₀)

omit [MonoidalDoubleCategory.{w, v'} D₀] in
/-- The 0-components `λ_ (F X)` of the left unitor `l_F` are natural in vertical 1-morphisms:
`leftUnitor_naturality` of `D₀` at `F f` (`(c_I ⊗ F) f = 𝟙 I ⊗ₘ F f`). -/
theorem leftUnitor_naturality {X Y : K₀} (f : X ⟶ Y) :
    (𝟙 (𝟙_ D₀) ⊗ₘ F.map f) ≫ (λ_ (F.obj Y)).hom = (λ_ (F.obj X)).hom ≫ F.map f := by
  rw [MonoidalCategory.id_tensorHom]
  exact MonoidalCategory.leftUnitor_naturality _

omit [MonoidalDoubleCategory.{w, v'} D₀] in
/-- The 0-components `ρ_ (F X)` of the right unitor `r_F` are natural in vertical 1-morphisms. -/
theorem rightUnitor_naturality {X Y : K₀} (f : X ⟶ Y) :
    (F.map f ⊗ₘ 𝟙 (𝟙_ D₀)) ≫ (ρ_ (F.obj Y)).hom = (ρ_ (F.obj X)).hom ≫ F.map f := by
  rw [MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.rightUnitor_naturality _

/-- The squares `l_⊗` of the left unitor are natural in squares (`tensorLeftUnitor_naturality` at
`F γ`; the constant functor sends `γ` to `1_{U_I}`, `const_mapSq_rfl`). -/
theorem leftUnitor_sq_naturality {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y} {N : Hor Z W}
    (γ : Sq f g M N) :
    vcomp (tensorSq (idSq (unit (𝟙_ D₀))) (F.mapSq γ rfl rfl) rfl rfl)
        (tensorLeftUnitor (F.mapHor N)).hom
        (leftUnitor_naturality F f) (leftUnitor_naturality F g) =
      vcomp (tensorLeftUnitor (F.mapHor M)).hom (F.mapSq γ rfl rfl) rfl rfl :=
  tensorLeftUnitor_naturality (F.mapSq γ rfl rfl) _ _ rfl rfl

/-- The squares `r_⊗` of the right unitor are natural in squares. -/
theorem rightUnitor_sq_naturality {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y}
    {N : Hor Z W} (γ : Sq f g M N) :
    vcomp (tensorSq (F.mapSq γ rfl rfl) (idSq (unit (𝟙_ D₀))) rfl rfl)
        (tensorRightUnitor (F.mapHor N)).hom
        (rightUnitor_naturality F f) (rightUnitor_naturality F g) =
      vcomp (tensorRightUnitor (F.mapHor M)).hom (F.mapSq γ rfl rfl) rfl rfl :=
  tensorRightUnitor_naturality (F.mapSq γ rfl rfl) _ _ rfl rfl

/-- (T1) for the left unitor `l_F : c_I ⊗ F ⇒ F`: `(c_I ⊗ F)_⊙ then l_⊗ = (l_⊗ ⊙ l_⊗) then F_⊙`,
where `(c_I ⊗ F)_⊙ = x then (l_{U_I} ⊗ F_⊙)` (`(c_I)_⊙ = l_{U_I}`, `DoubleFunctor.const`); this is
(6c) after the naturality of `l_⊗` in the square `F_⊙` (`leftUnitor_sq_hcomp_aux`). -/
theorem leftUnitor_sq_hcomp {X Y Z : K₀} (M : Hor X Y) (N : Hor Y Z) :
    vcomp ((tensorObj unitFunctor F).mapHcomp M N).hom (tensorLeftUnitor (F.mapHor (M ⊙ N))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorLeftUnitor (F.mapHor M)).hom (tensorLeftUnitor (F.mapHor N)).hom)
        (F.mapHcomp M N).hom (Category.comp_id _) (Category.comp_id _) :=
  leftUnitor_sq_hcomp_aux (F.mapHor M) (F.mapHor N) (F.mapHcomp M N).hom

/-- (T2) for the left unitor: `(c_I ⊗ F)_U then l_⊗ = U_{λ_} then F_U`, where
`(c_I ⊗ F)_U = u then (1 ⊗ F_U)`; this is (6d) after the naturality of `l_⊗` in `F_U`. -/
theorem leftUnitor_sq_unit (X : K₀) :
    vcomp ((tensorObj unitFunctor F).mapUnit X).hom (tensorLeftUnitor (F.mapHor (unit X))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (λ_ (F.obj X)).hom) (F.mapUnit X).hom
        (Category.comp_id _) (Category.comp_id _) :=
  leftUnitor_sq_unit_aux (F.mapUnit X).hom

/-- (T1) for the right unitor `r_F : F ⊗ c_I ⇒ F` ((6a) after the naturality of `r_⊗`). -/
theorem rightUnitor_sq_hcomp {X Y Z : K₀} (M : Hor X Y) (N : Hor Y Z) :
    vcomp ((tensorObj F unitFunctor).mapHcomp M N).hom (tensorRightUnitor (F.mapHor (M ⊙ N))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorRightUnitor (F.mapHor M)).hom (tensorRightUnitor (F.mapHor N)).hom)
        (F.mapHcomp M N).hom (Category.comp_id _) (Category.comp_id _) :=
  rightUnitor_sq_hcomp_aux (F.mapHor M) (F.mapHor N) (F.mapHcomp M N).hom

/-- (T2) for the right unitor ((6b) after the naturality of `r_⊗`). -/
theorem rightUnitor_sq_unit (X : K₀) :
    vcomp ((tensorObj F unitFunctor).mapUnit X).hom (tensorRightUnitor (F.mapHor (unit X))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (ρ_ (F.obj X)).hom) (F.mapUnit X).hom
        (Category.comp_id _) (Category.comp_id _) :=
  rightUnitor_sq_unit_aux (F.mapUnit X).hom

/-- **(c)** The left unitor `l_F : c_I ⊗ F ⇒ F` of the pseudomonoid, natural in `F : K → D`:
0-components `λ_ (F X)`, 1-cell components `l_⊗ = tensorLeftUnitor (F M)` (item (2): the unit of
`D₁` is `U_I`), (T1) `leftUnitor_sq_hcomp` from (6c), (T2) `leftUnitor_sq_unit` from (6d). The
node's `l : ⊗ ∘ (I, 1) ⇒ 1` is `leftUnitorTrans`, the instance at `F = 1_D`. -/
def leftUnitor : tensorObj unitFunctor F ⟶ F where
  app X := (λ_ (F.obj X)).hom
  naturality _ _ f := leftUnitor_naturality F f
  sq M := (tensorLeftUnitor (F.mapHor M)).hom
  sq_naturality := by
    intro X Y Z W f g M N γ
    show vcomp (tensorSq ((DoubleFunctor.const K₀ (𝟙_ D₀)).mapSq γ rfl rfl) (F.mapSq γ rfl rfl)
        rfl rfl) (tensorLeftUnitor (F.mapHor N)).hom _ _ =
      vcomp (tensorLeftUnitor (F.mapHor M)).hom (F.mapSq γ rfl rfl) rfl rfl
    rw [const_mapSq_rfl]
    exact leftUnitor_sq_naturality F γ
  sq_hcomp M N := leftUnitor_sq_hcomp F M N
  sq_unit X := leftUnitor_sq_unit F X

/-- **(c)** The right unitor `r_F : F ⊗ c_I ⇒ F`, natural in `F`: 0-components `ρ_ (F X)`,
1-cell components `r_⊗ = tensorRightUnitor (F M)`, (T1) from (6a), (T2) from (6b). The node's
`r : ⊗ ∘ (1, I) ⇒ 1` is `rightUnitorTrans`. -/
def rightUnitor : tensorObj F unitFunctor ⟶ F where
  app X := (ρ_ (F.obj X)).hom
  naturality _ _ f := rightUnitor_naturality F f
  sq M := (tensorRightUnitor (F.mapHor M)).hom
  sq_naturality := by
    intro X Y Z W f g M N γ
    show vcomp (tensorSq (F.mapSq γ rfl rfl) ((DoubleFunctor.const K₀ (𝟙_ D₀)).mapSq γ rfl rfl)
        rfl rfl) (tensorRightUnitor (F.mapHor N)).hom _ _ =
      vcomp (tensorRightUnitor (F.mapHor M)).hom (F.mapSq γ rfl rfl) rfl rfl
    rw [const_mapSq_rfl]
    exact rightUnitor_sq_naturality F γ
  sq_hcomp M N := rightUnitor_sq_hcomp F M N
  sq_unit X := rightUnitor_sq_unit F X

@[simp] theorem leftUnitor_app (X : K₀) : (leftUnitor F).app X = (λ_ (F.obj X)).hom := rfl
@[simp] theorem leftUnitor_sq {X Y : K₀} (M : Hor X Y) :
    (leftUnitor F).sq M = (tensorLeftUnitor (F.mapHor M)).hom := rfl
@[simp] theorem rightUnitor_app (X : K₀) : (rightUnitor F).app X = (ρ_ (F.obj X)).hom := rfl
@[simp] theorem rightUnitor_sq {X Y : K₀} (M : Hor X Y) :
    (rightUnitor F).sq M = (tensorRightUnitor (F.mapHor M)).hom := rfl

end Unitors

end MonoidalDoubleCategory

/-! ### Componentwise invertibility from `SqIso`s -/

namespace DoubleCategory.Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] {F G : DoubleFunctor D₀ E₀}

/-- The inverse squares (`InvSquares`, node `lem_double_transformation_iso_of_components`) of a
transformation `α` whose components are the forward morphisms of isomorphisms `e A` of `E₀` and
whose squares are the forward squares of invertible squares `s M : SqIso (e A) (e B) (F M) (G M)`
(`Cattrace.DoubleCategory.SqIso`, the form of the constraint squares of a monoidal double
category): `α_M⁻¹ := (s M).inv`, transported from `(e A).inv` to `inv (α_A)`. -/
noncomputable def InvSquares.ofSqIso (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (e : ∀ A, F.obj A ≅ G.obj A) (he : ∀ A, (e A).hom = α.app A)
    (s : ∀ {A B : D₀} (M : Hor A B), SqIso (e A) (e B) (F.mapHor M) (G.mapHor M))
    (hs : ∀ {A B : D₀} (M : Hor A B), Sq.cast (he A) (he B) (s M).hom = α.sq M) :
    α.InvSquares where
  sq M := Sq.cast (inv_eq_inv_of_hom_eq (e _) (he _)) (inv_eq_inv_of_hom_eq (e _) (he _)) (s M).inv
  hom_inv_id := by
    intro A B M
    rw [← hs M, vcomp_cast_cast _ _ _ _ _ _ _ _ (e A).hom_inv_id (e B).hom_inv_id]
    exact (s M).hom_inv_id
  inv_hom_id := by
    intro A B M
    rw [← hs M, vcomp_cast_cast _ _ _ _ _ _ _ _ (e A).inv_hom_id (e B).inv_hom_id]
    exact (s M).inv_hom_id
where
  /-- `(e A).inv = inv α_A` when `(e A).hom = α_A`. -/
  inv_eq_inv_of_hom_eq {X Y : E₀} (e : X ≅ Y) {f : X ⟶ Y} [IsIso f] (h : e.hom = f) :
      e.inv = inv f :=
    (IsIso.inv_eq_of_hom_inv_id (by rw [← h]; exact e.hom_inv_id)).symm

/-- A transformation whose components are the forward morphisms of isomorphisms and whose squares
are the forward squares of `SqIso`s over them is an isomorphism of `Dbl(D, E)`
(`isoOfComponents`). -/
noncomputable def isoOfSqIso (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (e : ∀ A, F.obj A ≅ G.obj A) (he : ∀ A, (e A).hom = α.app A)
    (s : ∀ {A B : D₀} (M : Hor A B), SqIso (e A) (e B) (F.mapHor M) (G.mapHor M))
    (hs : ∀ {A B : D₀} (M : Hor A B), Sq.cast (he A) (he B) (s M).hom = α.sq M) : F ≅ G :=
  isoOfComponents α (InvSquares.ofSqIso α e he s hs)

@[simp] theorem isoOfSqIso_hom (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (e : ∀ A, F.obj A ≅ G.obj A) (he : ∀ A, (e A).hom = α.app A)
    (s : ∀ {A B : D₀} (M : Hor A B), SqIso (e A) (e B) (F.mapHor M) (G.mapHor M))
    (hs : ∀ {A B : D₀} (M : Hor A B), Sq.cast (he A) (he B) (s M).hom = α.sq M) :
    (isoOfSqIso α e he s hs).hom = α := rfl

/-- The squares of the inverse of `isoOfSqIso`: the inverse squares `(s M).inv`, transported. -/
theorem isoOfSqIso_inv_sq (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (e : ∀ A, F.obj A ≅ G.obj A) (he : ∀ A, (e A).hom = α.app A)
    (s : ∀ {A B : D₀} (M : Hor A B), SqIso (e A) (e B) (F.mapHor M) (G.mapHor M))
    (hs : ∀ {A B : D₀} (M : Hor A B), Sq.cast (he A) (he B) (s M).hom = α.sq M)
    {A B : D₀} (M : Hor A B) :
    (isoOfSqIso α e he s hs).inv.sq M =
      Sq.cast (InvSquares.ofSqIso.inv_eq_inv_of_hom_eq (e A) (he A))
        (InvSquares.ofSqIso.inv_eq_inv_of_hom_eq (e B) (he B)) (s M).inv := rfl

end DoubleCategory.Transformation

namespace MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

section Isos

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
variable (F G H : DoubleFunctor K₀ D₀)

instance (X : K₀) : IsIso ((assoc F G H).app X) :=
  inferInstanceAs (IsIso (α_ (F.obj X) (G.obj X) (H.obj X)).hom)
instance (X : K₀) : IsIso ((leftUnitor F).app X) := inferInstanceAs (IsIso (λ_ (F.obj X)).hom)
instance (X : K₀) : IsIso ((rightUnitor F).app X) := inferInstanceAs (IsIso (ρ_ (F.obj X)).hom)

/-- **(b)** The associator is an invertible transformation: componentwise, by
`Transformation.isoOfComponents` (its components are the isomorphisms `α_` of `D₀`, its squares the
invertible squares `tensorAssociator`). -/
noncomputable def assocIso : tensorObj (tensorObj F G) H ≅ tensorObj F (tensorObj G H) :=
  Transformation.isoOfSqIso (assoc F G H) (fun X => α_ (F.obj X) (G.obj X) (H.obj X))
    (fun _ => rfl) (fun M => tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M))
    (fun _ => rfl)

/-- **(c)** The left unitor is an invertible transformation (componentwise). -/
noncomputable def leftUnitorIso : tensorObj unitFunctor F ≅ F :=
  Transformation.isoOfSqIso (leftUnitor F) (fun X => λ_ (F.obj X)) (fun _ => rfl)
    (fun M => tensorLeftUnitor (F.mapHor M)) (fun _ => rfl)

/-- **(c)** The right unitor is an invertible transformation (componentwise). -/
noncomputable def rightUnitorIso : tensorObj F unitFunctor ≅ F :=
  Transformation.isoOfSqIso (rightUnitor F) (fun X => ρ_ (F.obj X)) (fun _ => rfl)
    (fun M => tensorRightUnitor (F.mapHor M)) (fun _ => rfl)

@[simp] theorem assocIso_hom : (assocIso F G H).hom = assoc F G H := rfl
@[simp] theorem leftUnitorIso_hom : (leftUnitorIso F).hom = leftUnitor F := rfl
@[simp] theorem rightUnitorIso_hom : (rightUnitorIso F).hom = rightUnitor F := rfl

end Isos

/-! ### The node's instances: `⊗ ∘ (⊗ × 1)`, `⊗ ∘ (1 × ⊗)`, `⊗ ∘ (I, 1)`, `⊗ ∘ (1, I)` -/

section Instances

variable (D₀)

/-- The first projection `π₁ : D × D × D → D` (on Lean's `D₀ × (D₀ × D₀)`). -/
abbrev proj₁ : DoubleFunctor (D₀ × D₀ × D₀) D₀ := DoubleFunctor.fst D₀ (D₀ × D₀)
/-- The second projection `π₂ : D × D × D → D`. -/
abbrev proj₂ : DoubleFunctor (D₀ × D₀ × D₀) D₀ :=
  (DoubleFunctor.snd D₀ (D₀ × D₀)).comp (DoubleFunctor.fst D₀ D₀)
/-- The third projection `π₃ : D × D × D → D`. -/
abbrev proj₃ : DoubleFunctor (D₀ × D₀ × D₀) D₀ :=
  (DoubleFunctor.snd D₀ (D₀ × D₀)).comp (DoubleFunctor.snd D₀ D₀)

/-- **(f)** `⊗ ∘ (⊗ × 1) : D × D × D → D`, with `⊗ × 1 := (⊗ ∘ (π₁, π₂), π₃)` (node
`def_double_functor_constructions` (5)): `(A, B, C) ↦ (A ⊗ B) ⊗ C`, the double-functor form of
Mathlib's `leftAssocTensor`. -/
def tensorLeftAssoc : DoubleFunctor (D₀ × D₀ × D₀) D₀ :=
  tensorObj (tensorObj (proj₁ D₀) (proj₂ D₀)) (proj₃ D₀)

/-- **(f)** `⊗ ∘ (1 × ⊗) : D × D × D → D`, with `1 × ⊗ := (π₁, ⊗ ∘ (π₂, π₃))`:
`(A, B, C) ↦ A ⊗ (B ⊗ C)` (Mathlib's `rightAssocTensor`). -/
def tensorRightAssoc : DoubleFunctor (D₀ × D₀ × D₀) D₀ :=
  tensorObj (proj₁ D₀) (tensorObj (proj₂ D₀) (proj₃ D₀))

/-- **(f)** `⊗ ∘ (I, 1) : D → D`, `A ↦ I ⊗ A` (Mathlib's `tensorUnitLeft`), with `I` the constant
functor `c_I`. -/
def tensorUnitLeft : DoubleFunctor D₀ D₀ := tensorObj unitFunctor (DoubleFunctor.id D₀)

/-- **(f)** `⊗ ∘ (1, I) : D → D`, `A ↦ A ⊗ I` (Mathlib's `tensorUnitRight`). -/
def tensorUnitRight : DoubleFunctor D₀ D₀ := tensorObj (DoubleFunctor.id D₀) unitFunctor

/-- **(f)** `⊗ ∘ τ : D × D → D`, `(A, B) ↦ B ⊗ A`, with the twist `τ = (π₂, π₁)`
(`def_double_functor_constructions` (5)). -/
def tensorSwap : DoubleFunctor (D₀ × D₀) D₀ :=
  tensorObj (DoubleFunctor.snd D₀ D₀) (DoubleFunctor.fst D₀ D₀)

/-- **(b)** The node's associator `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)`, the associator family at the
three projections: 0-components `α_ A B C`, 1-cell components `tensorAssociator M N P`
(Shulman's `a_{A,B,C}` and `a_{M,N,P}` over them, item (3)), (T1) = (5a), (T2) = (5b). -/
def associatorTrans : tensorLeftAssoc D₀ ⟶ tensorRightAssoc D₀ :=
  assoc (proj₁ D₀) (proj₂ D₀) (proj₃ D₀)

/-- **(c)** The node's left unitor `l : ⊗ ∘ (I, 1) ⇒ 1`: 0-components `λ_ A`, 1-cell components
`tensorLeftUnitor M`, (T1) = (6c), (T2) = (6d). -/
def leftUnitorTrans : tensorUnitLeft D₀ ⟶ DoubleFunctor.id D₀ :=
  leftUnitor (DoubleFunctor.id D₀)

/-- **(c)** The node's right unitor `r : ⊗ ∘ (1, I) ⇒ 1`: 0-components `ρ_ A`, 1-cell components
`tensorRightUnitor M`, (T1) = (6a), (T2) = (6b). -/
def rightUnitorTrans : tensorUnitRight D₀ ⟶ DoubleFunctor.id D₀ :=
  rightUnitor (DoubleFunctor.id D₀)

/-- **(b)** `a` is invertible. -/
noncomputable def associatorIso : tensorLeftAssoc D₀ ≅ tensorRightAssoc D₀ :=
  assocIso (proj₁ D₀) (proj₂ D₀) (proj₃ D₀)
/-- **(c)** `l` is invertible. -/
noncomputable def leftUnitorTransIso : tensorUnitLeft D₀ ≅ DoubleFunctor.id D₀ :=
  leftUnitorIso (DoubleFunctor.id D₀)
/-- **(c)** `r` is invertible. -/
noncomputable def rightUnitorTransIso : tensorUnitRight D₀ ≅ DoubleFunctor.id D₀ :=
  rightUnitorIso (DoubleFunctor.id D₀)

variable {D₀}

@[simp] theorem associatorTrans_app (A : D₀ × D₀ × D₀) :
    (associatorTrans D₀).app A = (α_ A.1 A.2.1 A.2.2).hom := rfl
@[simp] theorem associatorTrans_sq {A B : D₀ × D₀ × D₀} (M : Hor A B) :
    (associatorTrans D₀).sq M = (tensorAssociator M.1 M.2.1 M.2.2).hom := rfl
@[simp] theorem leftUnitorTrans_app (A : D₀) : (leftUnitorTrans D₀).app A = (λ_ A).hom := rfl
@[simp] theorem leftUnitorTrans_sq {A B : D₀} (M : Hor A B) :
    (leftUnitorTrans D₀).sq M = (tensorLeftUnitor M).hom := rfl
@[simp] theorem rightUnitorTrans_app (A : D₀) : (rightUnitorTrans D₀).app A = (ρ_ A).hom := rfl
@[simp] theorem rightUnitorTrans_sq {A B : D₀} (M : Hor A B) :
    (rightUnitorTrans D₀).sq M = (tensorRightUnitor M).hom := rfl
@[simp] theorem associatorIso_hom : (associatorIso D₀).hom = associatorTrans D₀ := rfl
@[simp] theorem leftUnitorTransIso_hom : (leftUnitorTransIso D₀).hom = leftUnitorTrans D₀ := rfl
@[simp] theorem rightUnitorTransIso_hom : (rightUnitorTransIso D₀).hom = rightUnitorTrans D₀ := rfl

end Instances

end MonoidalDoubleCategory

/-! ### (e) The pseudomonoid axioms: the monoidal equations -/

namespace MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

section Kelly

variable {A A' C C' : D₀}

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- A square with a left inverse cancels on the left: `s then x = s then y → x = y`. -/
private theorem vcomp_left_cancel {B D E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ A}
    {g' : D ⟶ B} {M : Hor A B} {N : Hor C D} (s : Sq f g M N) (t : Sq f' g' N M)
    (hf : f' ≫ f = 𝟙 C) (hg : g' ≫ g = 𝟙 D) (hts : vcomp t s hf hg = idSq N)
    {u : C ⟶ E} {v : D ⟶ F} {P : Hor E F} {x y : Sq u v N P}
    {h : A ⟶ E} {k : B ⟶ F} (w₁ : f ≫ u = h) (w₂ : g ≫ v = k)
    (hxy : vcomp s x w₁ w₂ = vcomp s y w₁ w₂) : x = y := by
  subst w₁ w₂
  have key : ∀ z : Sq u v N P, vcomp t (vcomp s z rfl rfl)
      (by rw [← Category.assoc, hf, Category.id_comp])
      (by rw [← Category.assoc, hg, Category.id_comp]) = z := fun z => by
    rw [← DoubleCategory.vcomp_assoc t s z hf hg rfl rfl (Category.id_comp u) (Category.id_comp v),
      hts, DoubleCategory.id_vcomp]
  rw [← key x, ← key y, hxy]

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- A square with a right inverse cancels on the right: `x then s = y then s → x = y`. -/
private theorem vcomp_right_cancel {B D E F : D₀} {f : C ⟶ E} {g : D ⟶ F} {f' : E ⟶ C}
    {g' : F ⟶ D} {N : Hor C D} {P : Hor E F} (s : Sq f g N P) (t : Sq f' g' P N)
    (hf : f ≫ f' = 𝟙 C) (hg : g ≫ g' = 𝟙 D) (hst : vcomp s t hf hg = idSq N)
    {u : A ⟶ C} {v : B ⟶ D} {M : Hor A B} {x y : Sq u v M N}
    {h : A ⟶ E} {k : B ⟶ F} (w₁ : u ≫ f = h) (w₂ : v ≫ g = k)
    (hxy : vcomp x s w₁ w₂ = vcomp y s w₁ w₂) : x = y := by
  subst w₁ w₂
  have key : ∀ z : Sq u v M N, vcomp (vcomp z s rfl rfl) t
      (by rw [Category.assoc, hf, Category.comp_id])
      (by rw [Category.assoc, hg, Category.comp_id]) = z := fun z => by
    rw [DoubleCategory.vcomp_assoc z s t rfl rfl hf hg _ _ (Category.comp_id u) (Category.comp_id v),
      hst, DoubleCategory.vcomp_id]
  rw [← key x, ← key y, hxy]

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- An invertible square cancels on the left. -/
private theorem sqIso_vcomp_left_cancel {B D E F : D₀} {e : A ≅ C} {e' : B ≅ D} {M : Hor A B}
    {N : Hor C D} (s : SqIso e e' M N) {u : C ⟶ E} {v : D ⟶ F} {P : Hor E F} {x y : Sq u v N P}
    {h : A ⟶ E} {k : B ⟶ F} (w₁ : e.hom ≫ u = h) (w₂ : e'.hom ≫ v = k)
    (hxy : vcomp s.hom x w₁ w₂ = vcomp s.hom y w₁ w₂) : x = y :=
  vcomp_left_cancel s.hom s.inv e.inv_hom_id e'.inv_hom_id s.inv_hom_id w₁ w₂ hxy

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- An invertible square cancels on the right. -/
private theorem sqIso_vcomp_right_cancel {B D E F : D₀} {e : C ≅ E} {e' : D ≅ F} {N : Hor C D}
    {P : Hor E F} (s : SqIso e e' N P) {u : A ⟶ C} {v : B ⟶ D} {M : Hor A B} {x y : Sq u v M N}
    {h : A ⟶ E} {k : B ⟶ F} (w₁ : u ≫ e.hom = h) (w₂ : v ≫ e'.hom = k)
    (hxy : vcomp x s.hom w₁ w₂ = vcomp y s.hom w₁ w₂) : x = y :=
  vcomp_right_cancel s.hom s.inv e.hom_inv_id e'.hom_inv_id s.hom_inv_id w₁ w₂ hxy

/-- `(s⁻¹ ⊗ 1_P) then (s ⊗ 1_P) = 1` for an invertible square `s`: the left inverse of `s ⊗ 1_P`. -/
private theorem tensorSq_inv_hom_idSq {B D E F : D₀} {e : A ≅ C} {e' : B ≅ D} {M : Hor A B}
    {N : Hor C D} (s : SqIso e e' M N) (P : Hor E F)
    (w₁ : (e.inv ⊗ₘ 𝟙 E) ≫ (e.hom ⊗ₘ 𝟙 E) = 𝟙 (C ⊗ E))
    (w₂ : (e'.inv ⊗ₘ 𝟙 F) ≫ (e'.hom ⊗ₘ 𝟙 F) = 𝟙 (D ⊗ F)) :
    vcomp (tensorSq s.inv (idSq P) rfl rfl) (tensorSq s.hom (idSq P) rfl rfl) w₁ w₂ =
      idSq (N ⊗ₕ P) := by
  rw [← tensorSq_vcomp' s.inv s.hom (idSq P) (idSq P) e.inv_hom_id e'.inv_hom_id
    (Category.id_comp _) (Category.id_comp _) rfl rfl rfl rfl w₁ w₂
    (MonoidalCategory.id_tensorHom_id _ _) (MonoidalCategory.id_tensorHom_id _ _),
    s.inv_hom_id, DoubleCategory.id_vcomp, tensorSq_id]

/-- `1_P ⊗ (α then β) = (1_P ⊗ α) then (1_P ⊗ β)`, at any boundary witnesses. -/
private theorem tensorSq_idSq_vcomp {B D E F A₂ B₂ : D₀} {f : A ⟶ C} {g : B ⟶ D} {f₂ : C ⟶ A₂}
    {g₂ : D ⟶ B₂} {f₁₂ : A ⟶ A₂} {g₁₂ : B ⟶ B₂} {M : Hor A B} {N : Hor C D} {Q : Hor A₂ B₂}
    (P : Hor E F) (α : Sq f g M N) (β : Sq f₂ g₂ N Q) (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂)
    {h : E ⊗ A ⟶ E ⊗ A₂} {k : F ⊗ B ⟶ F ⊗ B₂} (w₁ : 𝟙 E ⊗ₘ f₁₂ = h) (w₂ : 𝟙 F ⊗ₘ g₁₂ = k)
    (w₁' : (𝟙 E ⊗ₘ f) ≫ (𝟙 E ⊗ₘ f₂) = h) (w₂' : (𝟙 F ⊗ₘ g) ≫ (𝟙 F ⊗ₘ g₂) = k) :
    tensorSq (idSq P) (vcomp α β hf hg) w₁ w₂ =
      vcomp (tensorSq (idSq P) α rfl rfl) (tensorSq (idSq P) β rfl rfl) w₁' w₂' := by
  have := tensorSq_vcomp' (idSq P) (idSq P) α β (Category.id_comp _) (Category.id_comp _) hf hg
    rfl rfl rfl rfl w₁' w₂' w₁ w₂
  rwa [DoubleCategory.id_vcomp] at this

/-- `(α then β) ⊗ 1_P = (α ⊗ 1_P) then (β ⊗ 1_P)`, at any boundary witnesses. -/
private theorem tensorSq_vcomp_idSq {B D E F A₂ B₂ : D₀} {f : A ⟶ C} {g : B ⟶ D} {f₂ : C ⟶ A₂}
    {g₂ : D ⟶ B₂} {f₁₂ : A ⟶ A₂} {g₁₂ : B ⟶ B₂} {M : Hor A B} {N : Hor C D} {Q : Hor A₂ B₂}
    (P : Hor E F) (α : Sq f g M N) (β : Sq f₂ g₂ N Q) (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂)
    {h : A ⊗ E ⟶ A₂ ⊗ E} {k : B ⊗ F ⟶ B₂ ⊗ F} (w₁ : f₁₂ ⊗ₘ 𝟙 E = h) (w₂ : g₁₂ ⊗ₘ 𝟙 F = k)
    (w₁' : (f ⊗ₘ 𝟙 E) ≫ (f₂ ⊗ₘ 𝟙 E) = h) (w₂' : (g ⊗ₘ 𝟙 F) ≫ (g₂ ⊗ₘ 𝟙 F) = k) :
    tensorSq (vcomp α β hf hg) (idSq P) w₁ w₂ =
      vcomp (tensorSq α (idSq P) rfl rfl) (tensorSq β (idSq P) rfl rfl) w₁' w₂' := by
  have := tensorSq_vcomp' α β (idSq P) (idSq P) hf hg (Category.id_comp _) (Category.id_comp _)
    rfl rfl rfl rfl w₁' w₂' w₁ w₂
  rwa [DoubleCategory.id_vcomp] at this

/-- Tensoring with `1_{U_I}` on the left is injective on squares: `l_⊗` is natural
(`tensorLeftUnitor_naturality`) and invertible. -/
private theorem tensorSq_unit_left_injective {B D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B}
    {N : Hor C D} {x y : Sq f g M N}
    (hxy : tensorSq (idSq (unit (𝟙_ D₀))) x rfl rfl = tensorSq (idSq (unit (𝟙_ D₀))) y rfl rfl) :
    x = y := by
  refine sqIso_vcomp_left_cancel (tensorLeftUnitor M) rfl rfl ?_
  rw [← tensorLeftUnitor_naturality x (by simp) (by simp) rfl rfl,
    ← tensorLeftUnitor_naturality y (by simp) (by simp) rfl rfl, hxy]

/-- Tensoring with `1_{U_I}` on the right is injective on squares: `r_⊗` is natural
(`tensorRightUnitor_naturality`) and invertible. -/
private theorem tensorSq_unit_right_injective {B D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B}
    {N : Hor C D} {x y : Sq f g M N}
    (hxy : tensorSq x (idSq (unit (𝟙_ D₀))) rfl rfl = tensorSq y (idSq (unit (𝟙_ D₀))) rfl rfl) :
    x = y := by
  refine sqIso_vcomp_left_cancel (tensorRightUnitor M) rfl rfl ?_
  rw [← tensorRightUnitor_naturality x (by simp) (by simp) rfl rfl,
    ← tensorRightUnitor_naturality y (by simp) (by simp) rfl rfl, hxy]

/-- **Kelly's left unit law in `D₁`**: `l_⊗ ⊗ 1_N = a_⊗ then l_⊗` as squares
`(U_I ⊗ M) ⊗ N → M ⊗ N`, over any boundary `h` presented on the left as `(λ_ A).hom ⊗ₘ 𝟙 C` and on
the right as `(α_ (𝟙_ D₀) A C).hom ≫ (λ_ (A ⊗ C)).hom` (equal by `leftUnitor_tensor_hom` of `D₀`).
The derived unit law of a monoidal category (Kelly 1964; Mathlib's `leftUnitor_tensor_hom`), for
the monoidal category `D₁` of a monoidal double category, in the witnessed-square calculus.

**Proof** (Mathlib's, transcribed to `D₁`). Both sides are squares `(U_I ⊗ M) ⊗ N → M ⊗ N`; since
`1_{U_I} ⊗ −` is injective on squares (`(1_{U_I} ⊗ α) = l_⊗⁻¹ then α then l_⊗` by
`tensorLeftUnitor_naturality` and `tensorLeftUnitor.hom_inv_id`), it suffices to compare
`1_{U_I} ⊗ (l_⊗ ⊗ 1_N)` with `1_{U_I} ⊗ (a_⊗ then l_⊗)`. By the pentagon of `D₁` at
`(U_I, U_I, M, N)` (`tensor_pentagon`), `(a_⊗ ⊗ 1) then a_⊗ then (1 ⊗ a_⊗) = a_⊗ then a_⊗`; by the
triangle (`tensor_triangle`) at `(U_I, M)` tensored with `1_N`, `(a_⊗ ⊗ 1) then ((1 ⊗ l_⊗) ⊗ 1) =
(r_⊗ ⊗ 1) ⊗ 1`, and at `(U_I, M ⊗ N)`, `a_⊗ then (1 ⊗ l_⊗) = r_⊗ ⊗ 1`; the naturality of `a_⊗`
(`tensorAssociator_naturality`) moves `(1 ⊗ l_⊗) ⊗ 1` and `r_⊗ ⊗ 1` across `a_⊗`. After composing
both sides on the left with the invertible squares `a_⊗` at `(U_I, U_I ⊗ M, N)` and `a_⊗ ⊗ 1_N` at
`(U_I, U_I, M)` (Mathlib's two `cancel_epi`), the pentagon and the triangle at `(U_I, M ⊗ N)` turn
`1_{U_I} ⊗ (a_⊗ then l_⊗)` into `a_⊗ then (r_⊗ ⊗ 1)`, and the naturality, the triangle at `(U_I, M)`
and the naturality again turn `1_{U_I} ⊗ (l_⊗ ⊗ 1_N)` into the same, whence the claim. Every step is
an equation in one type `Sq h k _ _` with the corresponding `D₀` equation as boundary witness, each
discharged by `monoidal_coherence`. -/
theorem tensorLeftUnitor_tensor (M : Hor A A') (N : Hor C C')
    {h : (𝟙_ D₀ ⊗ A) ⊗ C ⟶ A ⊗ C} {k : (𝟙_ D₀ ⊗ A') ⊗ C' ⟶ A' ⊗ C'}
    (w₁ : (λ_ A).hom ⊗ₘ 𝟙 C = h) (w₂ : (λ_ A').hom ⊗ₘ 𝟙 C' = k)
    (w₁' : (α_ (𝟙_ D₀) A C).hom ≫ (λ_ (A ⊗ C)).hom = h)
    (w₂' : (α_ (𝟙_ D₀) A' C').hom ≫ (λ_ (A' ⊗ C')).hom = k) :
    tensorSq (tensorLeftUnitor M).hom (idSq N) w₁ w₂ =
      vcomp (tensorAssociator (unit (𝟙_ D₀)) M N).hom (tensorLeftUnitor (M ⊗ₕ N)).hom w₁' w₂' := by
  subst w₁ w₂
  apply tensorSq_unit_left_injective
  apply sqIso_vcomp_left_cancel (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀) ⊗ₕ M) N) rfl rfl
  refine vcomp_left_cancel (tensorSq (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M).hom
    (idSq N) rfl rfl) (tensorSq (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M).inv (idSq N)
    rfl rfl) (by simp) (by simp) (tensorSq_inv_hom_idSq _ _ _ _) rfl rfl ?_
  -- the right-hand side: `1 ⊗ (a then l)` split, the pentagon, the triangle at `(U_I, M ⊗ N)`
  rw [tensorSq_idSq_vcomp (unit (𝟙_ D₀)) (tensorAssociator (unit (𝟙_ D₀)) M N).hom
      (tensorLeftUnitor (M ⊗ₕ N)).hom w₁' w₂' rfl rfl _ _,
    ← DoubleCategory.vcomp_assoc
      (tensorSq (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M).hom (idSq N) rfl rfl)
      (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀) ⊗ₕ M) N).hom
      (vcomp (tensorSq (idSq (unit (𝟙_ D₀))) (tensorAssociator (unit (𝟙_ D₀)) M N).hom rfl rfl)
        (tensorSq (idSq (unit (𝟙_ D₀))) (tensorLeftUnitor (M ⊗ₕ N)).hom rfl rfl) _ _)
      rfl rfl _ _ _ _ _ _,
    ← DoubleCategory.vcomp_assoc _
      (tensorSq (idSq (unit (𝟙_ D₀))) (tensorAssociator (unit (𝟙_ D₀)) M N).hom rfl rfl)
      (tensorSq (idSq (unit (𝟙_ D₀))) (tensorLeftUnitor (M ⊗ₕ N)).hom rfl rfl) rfl rfl _ _ _ _ _ _,
    tensor_pentagon (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M N rfl rfl _ _,
    DoubleCategory.vcomp_assoc (tensorAssociator (unit (𝟙_ D₀) ⊗ₕ unit (𝟙_ D₀)) M N).hom
      (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) (M ⊗ₕ N)).hom _ _ _ rfl rfl _ _ _ _,
    tensor_triangle (unit (𝟙_ D₀)) (M ⊗ₕ N) rfl rfl _ _]
  -- the left-hand side: naturality of `a`, `(a then (1 ⊗ l)) ⊗ 1`, the triangle at `(U_I, M)`,
  -- naturality of `a` again
  rw [← tensorAssociator_naturality' (idSq (unit (𝟙_ D₀))) (tensorLeftUnitor M).hom (idSq N)
      rfl rfl rfl rfl rfl rfl rfl rfl _ _ rfl rfl,
    ← DoubleCategory.vcomp_assoc
      (tensorSq (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M).hom (idSq N) rfl rfl)
      (tensorSq (tensorSq (idSq (unit (𝟙_ D₀))) (tensorLeftUnitor M).hom rfl rfl) (idSq N) rfl rfl)
      (tensorAssociator (unit (𝟙_ D₀)) M N).hom rfl rfl _ _ _ _ _ _,
    ← tensorSq_vcomp_idSq N (tensorAssociator (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) M).hom
      (tensorSq (idSq (unit (𝟙_ D₀))) (tensorLeftUnitor M).hom rfl rfl) rfl rfl _ _ rfl rfl,
    tensor_triangle (unit (𝟙_ D₀)) M rfl rfl _ _,
    tensorAssociator_naturality' (tensorRightUnitor (unit (𝟙_ D₀))).hom (idSq M) (idSq N) _ _ _ _
      (MonoidalCategory.id_tensorHom_id _ _) (MonoidalCategory.id_tensorHom_id _ _) _ _ _ _ _ _,
    tensorSq_id]
  all_goals monoidal_coherence

/-- **Kelly's right unit law in `D₁`**: `r_⊗ = a_⊗ then (1_M ⊗ r_⊗)` as squares
`(M ⊗ N) ⊗ U_I → M ⊗ N`, over any boundary `h` presented on the left as `(ρ_ (A ⊗ C)).hom` and on
the right as `(α_ A C (𝟙_ D₀)).hom ≫ (𝟙 A ⊗ₘ (ρ_ C).hom)` (equal by `rightUnitor_tensor_hom`).

**Proof**: the mirror of `tensorLeftUnitor_tensor`: `− ⊗ 1_{U_I}` is injective on squares (by
`tensorRightUnitor_naturality`), and `(a_⊗ then (1 ⊗ r_⊗)) ⊗ 1_{U_I}` equals `r_⊗ ⊗ 1_{U_I}` after
composing both on the right with the invertible `a_⊗` at `(M, N, U_I)` (which cancels): the
triangle at `(M ⊗ N, U_I)`, the naturality of `a_⊗`, the pentagon at `(M, N, U_I, U_I)` and the
triangle at `(N, U_I)` tensored with `1_M` on one side; `(a_⊗ ⊗ 1) then ((1 ⊗ r_⊗) ⊗ 1)` and the
naturality of `a_⊗` on the other. -/
theorem tensorRightUnitor_tensor (M : Hor A A') (N : Hor C C')
    {h : (A ⊗ C) ⊗ 𝟙_ D₀ ⟶ A ⊗ C} {k : (A' ⊗ C') ⊗ 𝟙_ D₀ ⟶ A' ⊗ C'}
    (w₁ : (ρ_ (A ⊗ C)).hom = h) (w₂ : (ρ_ (A' ⊗ C')).hom = k)
    (w₁' : (α_ A C (𝟙_ D₀)).hom ≫ (𝟙 A ⊗ₘ (ρ_ C).hom) = h)
    (w₂' : (α_ A' C' (𝟙_ D₀)).hom ≫ (𝟙 A' ⊗ₘ (ρ_ C').hom) = k) :
    Sq.cast w₁ w₂ (tensorRightUnitor (M ⊗ₕ N)).hom =
      vcomp (tensorAssociator M N (unit (𝟙_ D₀))).hom
        (tensorSq (idSq M) (tensorRightUnitor N).hom rfl rfl) w₁' w₂' := by
  subst w₁ w₂
  rw [Sq.cast_rfl]
  have tri : ∀ X : D₀, (α_ X (𝟙_ D₀) (𝟙_ D₀)).hom ≫ (𝟙 X ⊗ₘ (λ_ (𝟙_ D₀)).hom) =
      (ρ_ X).hom ⊗ₘ 𝟙 (𝟙_ D₀) := fun X => by monoidal_coherence
  have w : ∀ X Y : D₀, 𝟙 X ⊗ₘ ((ρ_ Y).hom ⊗ₘ 𝟙 (𝟙_ D₀)) =
      (𝟙 X ⊗ₘ (α_ Y (𝟙_ D₀) (𝟙_ D₀)).hom) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (λ_ (𝟙_ D₀)).hom)) :=
    fun X Y => by monoidal_coherence
  apply tensorSq_unit_right_injective
  apply sqIso_vcomp_right_cancel (tensorAssociator M N (unit (𝟙_ D₀))) rfl rfl
  -- the left-hand side: the triangle at `(M ⊗ N, U_I)`, naturality of `a`, the pentagon,
  -- `1 ⊗ (a then (1 ⊗ l))`, the triangle at `(N, U_I)`
  rw [← tensor_triangle (M ⊗ₕ N) (unit (𝟙_ D₀)) _ _ rfl rfl,
    DoubleCategory.vcomp_assoc (tensorAssociator (M ⊗ₕ N) (unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom
      (tensorSq (idSq (M ⊗ₕ N)) (tensorLeftUnitor (unit (𝟙_ D₀))).hom rfl rfl)
      (tensorAssociator M N (unit (𝟙_ D₀))).hom _ _ rfl rfl _ _ _ _,
    ← tensorSq_id M N,
    tensorAssociator_naturality' (idSq M) (idSq N) (tensorLeftUnitor (unit (𝟙_ D₀))).hom
      (MonoidalCategory.id_tensorHom_id _ _) (MonoidalCategory.id_tensorHom_id _ _) rfl rfl
      rfl rfl rfl rfl rfl rfl _ _,
    ← DoubleCategory.vcomp_assoc (tensorAssociator (M ⊗ₕ N) (unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom
      (tensorAssociator M N (unit (𝟙_ D₀) ⊗ₕ unit (𝟙_ D₀))).hom
      (tensorSq (idSq M) (tensorSq (idSq N) (tensorLeftUnitor (unit (𝟙_ D₀))).hom rfl rfl) rfl rfl)
      rfl rfl _ _ _ _ _ _,
    ← tensor_pentagon M N (unit (𝟙_ D₀)) (unit (𝟙_ D₀)) _ _ rfl rfl,
    DoubleCategory.vcomp_assoc
      (vcomp (tensorSq (tensorAssociator M N (unit (𝟙_ D₀))).hom (idSq (unit (𝟙_ D₀))) rfl rfl)
        (tensorAssociator M (N ⊗ₕ unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom rfl rfl)
      (tensorSq (idSq M) (tensorAssociator N (unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom rfl rfl)
      (tensorSq (idSq M) (tensorSq (idSq N) (tensorLeftUnitor (unit (𝟙_ D₀))).hom rfl rfl) rfl rfl)
      _ _ rfl rfl _ _ _ _,
    ← tensorSq_idSq_vcomp M (tensorAssociator N (unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom
      (tensorSq (idSq N) (tensorLeftUnitor (unit (𝟙_ D₀))).hom rfl rfl) (tri C) (tri C') _ _ rfl rfl,
    tensor_triangle N (unit (𝟙_ D₀)) _ _ rfl rfl]
  -- the right-hand side: `(a then (1 ⊗ r)) ⊗ 1` split, naturality of `a`
  rw [tensorSq_vcomp_idSq (unit (𝟙_ D₀)) (tensorAssociator M N (unit (𝟙_ D₀))).hom
      (tensorSq (idSq M) (tensorRightUnitor N).hom rfl rfl) w₁' w₂' rfl rfl _ _,
    DoubleCategory.vcomp_assoc
      (tensorSq (tensorAssociator M N (unit (𝟙_ D₀))).hom (idSq (unit (𝟙_ D₀))) rfl rfl)
      (tensorSq (tensorSq (idSq M) (tensorRightUnitor N).hom rfl rfl) (idSq (unit (𝟙_ D₀))) rfl rfl)
      (tensorAssociator M N (unit (𝟙_ D₀))).hom _ _ rfl rfl _ _ _ _,
    tensorAssociator_naturality' (idSq M) (tensorRightUnitor N).hom (idSq (unit (𝟙_ D₀)))
      rfl rfl rfl rfl rfl rfl (w A C) (w A' C') rfl rfl _ _,
    ← DoubleCategory.vcomp_assoc
      (tensorSq (tensorAssociator M N (unit (𝟙_ D₀))).hom (idSq (unit (𝟙_ D₀))) rfl rfl)
      (tensorAssociator M (N ⊗ₕ unit (𝟙_ D₀)) (unit (𝟙_ D₀))).hom
      (tensorSq (idSq M) (tensorSq (tensorRightUnitor N).hom (idSq (unit (𝟙_ D₀))) rfl rfl)
        (w A C) (w A' C'))
      rfl rfl _ _ _ _ _ _]
  all_goals monoidal_coherence

end Kelly

section CastHelpers

variable {A B C D E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D} {P : Hor E F}

/-- Cast commutes with the tensor of squares (the analogue of `Sq.cast_vcomp`). -/
theorem tensorSq_cast {A' B' C' D' : D₀} {f' : C ⟶ C'} {g' : D ⟶ D'} {N' : Hor C' D'}
    {M' : Hor A' B'} {f₀ : A ⟶ A'} {g₀ : B ⟶ B'} (α : Sq f₀ g₀ M M') (β : Sq f' g' N N')
    {h h₁ : A ⊗ C ⟶ A' ⊗ C'} {k k₁ : B ⊗ D ⟶ B' ⊗ D'} (hf : f₀ ⊗ₘ f' = h) (hg : g₀ ⊗ₘ g' = k)
    (p : h = h₁) (q : k = k₁) :
    Sq.cast p q (tensorSq α β hf hg) = tensorSq α β (hf.trans p) (hg.trans q) := by
  subst p q; rfl

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- A cast on the first factor of a vertical composite is absorbed into the witnesses. -/
theorem vcomp_cast_left {f₁ : A ⟶ C} {g₁ : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F} {f'' : A ⟶ E}
    {g'' : B ⟶ F} (p : f = f₁) (q : g = g₁) (α : Sq f g M N) (β : Sq f' g' N P)
    (h : f₁ ≫ f' = f'') (k : g₁ ≫ g' = g'') (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp (Sq.cast p q α) β h k = vcomp α β h' k' := by
  subst p q; rfl

omit [MonoidalCategory D₀] [MonoidalDoubleCategory.{w, v'} D₀] in
/-- A cast on the second factor of a vertical composite is absorbed into the witnesses. -/
theorem vcomp_cast_right {f' f₁' : C ⟶ E} {g' g₁' : D ⟶ F} {f'' : A ⟶ E} {g'' : B ⟶ F}
    (p : f' = f₁') (q : g' = g₁') (α : Sq f g M N) (β : Sq f' g' N P)
    (h : f ≫ f₁' = f'') (k : g ≫ g₁' = g'') (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp α (Sq.cast p q β) h k = vcomp α β h' k' := by
  subst p q; rfl

end CastHelpers

section Pseudomonoid

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
variable (F G H K : DoubleFunctor K₀ D₀)

/-- **(e) The pentagon** of the pseudomonoid, as an equation of transformations in `Dbl(K, D)`:
`(a ⊗ 1) ⊙ a ⊙ (1 ⊗ a) = a ⊙ a : ((F ⊗ G) ⊗ H) ⊗ K ⇒ F ⊗ (G ⊗ (H ⊗ K))` (at the four projections
of `D⁴` this is the node's `⊗(⊗ × 1)(⊗ × 1 × 1) ⇒ ⊗(1 × ⊗)(1 × 1 × ⊗)`). Componentwise
(`Transformation.ext`): on 0-components the pentagon of `D₀` (Mathlib's `pentagon`), on 1-cell
components the pentagon of `D₁` (`tensor_pentagon`, item (1)). -/
theorem pentagon :
    tensorHom (assoc F G H) (𝟙 K) ≫ assoc F (tensorObj G H) K ≫ tensorHom (𝟙 F) (assoc G H K) =
      assoc (tensorObj F G) H K ≫ assoc F G (tensorObj H K) := by
  have hA : ∀ X : K₀, ((α_ (F.obj X) (G.obj X) (H.obj X)).hom ⊗ₘ 𝟙 (K.obj X)) ≫
      ((α_ (F.obj X) (G.obj X ⊗ H.obj X) (K.obj X)).hom ≫
        (𝟙 (F.obj X) ⊗ₘ (α_ (G.obj X) (H.obj X) (K.obj X)).hom)) =
      (α_ (F.obj X ⊗ G.obj X) (H.obj X) (K.obj X)).hom ≫
        (α_ (F.obj X) (G.obj X) (H.obj X ⊗ K.obj X)).hom := by
    intro X
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.pentagon]
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (vcomp (tensorSq (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom
          (idSq (K.mapHor M)) rfl rfl)
        (vcomp (tensorAssociator (F.mapHor M) (G.mapHor M ⊗ₕ H.mapHor M) (K.mapHor M)).hom
          (tensorSq (idSq (F.mapHor M))
            (tensorAssociator (G.mapHor M) (H.mapHor M) (K.mapHor M)).hom rfl rfl) rfl rfl)
        rfl rfl) =
    vcomp (tensorAssociator (F.mapHor M ⊗ₕ G.mapHor M) (H.mapHor M) (K.mapHor M)).hom
      (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M ⊗ₕ K.mapHor M)).hom rfl rfl
  rw [Sq.cast_vcomp, ← DoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl
    ((Category.assoc _ _ _).trans (hA X)) ((Category.assoc _ _ _).trans (hA Y))]
  exact tensor_pentagon _ _ _ _ _ _ rfl rfl

/-- **(e) The triangle**: `a ⊙ (1 ⊗ l) = r ⊗ 1 : (F ⊗ I) ⊗ G ⇒ F ⊗ G` (Stay's `μ`). Componentwise:
the triangle of `D₀` and of `D₁` (`tensor_triangle`). -/
theorem triangle :
    assoc F unitFunctor G ≫ tensorHom (𝟙 F) (leftUnitor G) = tensorHom (rightUnitor F) (𝟙 G) := by
  have hA : ∀ X : K₀, (α_ (F.obj X) (𝟙_ D₀) (G.obj X)).hom ≫
      (𝟙 (F.obj X) ⊗ₘ (λ_ (G.obj X)).hom) = (ρ_ (F.obj X)).hom ⊗ₘ 𝟙 (G.obj X) := by
    intro X
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.triangle]
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (vcomp (tensorAssociator (F.mapHor M) (unit (𝟙_ D₀)) (G.mapHor M)).hom
        (tensorSq (idSq (F.mapHor M)) (tensorLeftUnitor (G.mapHor M)).hom rfl rfl) rfl rfl) =
    tensorSq (tensorRightUnitor (F.mapHor M)).hom (idSq (G.mapHor M)) rfl rfl
  rw [Sq.cast_vcomp]
  exact tensor_triangle _ _ _ _ rfl rfl

/-- **(e) The left unit law** `l ⊗ 1 = a ⊙ l : (I ⊗ F) ⊗ G ⇒ F ⊗ G` (Stay's `λ`; the derived unit
law `leftUnitor_tensor_hom` of `D₀` and `tensorLeftUnitor_tensor` of `D₁`). -/
theorem leftUnitor_tensor :
    tensorHom (leftUnitor F) (𝟙 G) = assoc unitFunctor F G ≫ leftUnitor (tensorObj F G) := by
  have hA : ∀ X : K₀, (λ_ (F.obj X)).hom ⊗ₘ 𝟙 (G.obj X) =
      (α_ (𝟙_ D₀) (F.obj X) (G.obj X)).hom ≫ (λ_ (F.obj X ⊗ G.obj X)).hom := by
    intro X
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom,
      Iso.hom_inv_id_assoc]
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (tensorSq (tensorLeftUnitor (F.mapHor M)).hom (idSq (G.mapHor M)) rfl rfl) =
    vcomp (tensorAssociator (unit (𝟙_ D₀)) (F.mapHor M) (G.mapHor M)).hom
      (tensorLeftUnitor (F.mapHor M ⊗ₕ G.mapHor M)).hom rfl rfl
  rw [tensorSq_cast]
  exact tensorLeftUnitor_tensor _ _ _ _ rfl rfl

/-- **(e) The right unit law** `r = a ⊙ (1 ⊗ r) : (F ⊗ G) ⊗ I ⇒ F ⊗ G` (Stay's `ρ`; the derived
unit law `rightUnitor_tensor_hom` of `D₀` and `tensorRightUnitor_tensor` of `D₁`). -/
theorem rightUnitor_tensor :
    rightUnitor (tensorObj F G) = assoc F G unitFunctor ≫ tensorHom (𝟙 F) (rightUnitor G) := by
  have hA : ∀ X : K₀, (ρ_ (F.obj X ⊗ G.obj X)).hom =
      (α_ (F.obj X) (G.obj X) (𝟙_ D₀)).hom ≫ (𝟙 (F.obj X) ⊗ₘ (ρ_ (G.obj X)).hom) := by
    intro X
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y) (tensorRightUnitor (F.mapHor M ⊗ₕ G.mapHor M)).hom =
    vcomp (tensorAssociator (F.mapHor M) (G.mapHor M) (unit (𝟙_ D₀))).hom
      (tensorSq (idSq (F.mapHor M)) (tensorRightUnitor (G.mapHor M)).hom rfl rfl) rfl rfl
  exact tensorRightUnitor_tensor _ _ _ _ rfl rfl

end Pseudomonoid

end MonoidalDoubleCategory

/-! ### (d) The braiding, in the symmetric case -/

namespace SymmetricMonoidalDoubleCategory

open MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [SymmetricCategory D₀]
  [DoubleCategory.{w, v'} D₀] [MonoidalDoubleCategory.{w, v'} D₀]
  [SymmetricMonoidalDoubleCategory.{w, v'} D₀]

section Helpers

variable {A B C D A' B' C' D' : D₀}

/-- `tensorBraiding_naturality` at arbitrary boundary witnesses (by `subst`). -/
theorem tensorBraiding_naturality' {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'}
    (α : Sq f g M M') (β : Sq f' g' N N') {a : A ⊗ C ⟶ A' ⊗ C'} {b : B ⊗ D ⟶ B' ⊗ D'}
    {a' : C ⊗ A ⟶ C' ⊗ A'} {b' : D ⊗ B ⟶ D' ⊗ B'}
    (h₁ : f ⊗ₘ f' = a) (k₁ : g ⊗ₘ g' = b) (h₂ : f' ⊗ₘ f = a') (k₂ : g' ⊗ₘ g = b')
    {h : A ⊗ C ⟶ C' ⊗ A'} {k : B ⊗ D ⟶ D' ⊗ B'}
    (w₁ : a ≫ (β_ A' C').hom = h) (w₂ : b ≫ (β_ B' D').hom = k)
    (w₁' : (β_ A C).hom ≫ a' = h) (w₂' : (β_ B D).hom ≫ b' = k) :
    vcomp (tensorSq α β h₁ k₁) (tensorBraiding M' N').hom w₁ w₂ =
      vcomp (tensorBraiding M N).hom (tensorSq β α h₂ k₂) w₁' w₂' := by
  subst h₁ k₁ h₂ k₂
  exact tensorBraiding_naturality α β w₁ w₂ w₁' w₂'

/-- Naturality of `s_⊗` in globular squares, over `(β_).hom`. -/
theorem tensorG_braiding_naturality {M M' : Hor A B} {N N' : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M M')
    (β : Sq (𝟙 C) (𝟙 D) N N') {h : A ⊗ C ⟶ C ⊗ A} {k : B ⊗ D ⟶ D ⊗ B}
    (w₁ : 𝟙 (A ⊗ C) ≫ (β_ A C).hom = h) (w₂ : 𝟙 (B ⊗ D) ≫ (β_ B D).hom = k)
    (w₁' : (β_ A C).hom ≫ 𝟙 (C ⊗ A) = h) (w₂' : (β_ B D).hom ≫ 𝟙 (D ⊗ B) = k) :
    vcomp (tensorG α β) (tensorBraiding M' N').hom w₁ w₂ =
      vcomp (tensorBraiding M N).hom (tensorG β α) w₁' w₂' :=
  tensorBraiding_naturality' α β _ _ _ _ w₁ w₂ w₁' w₂'

end Helpers

section HelpersBraiding

variable {A₁ A₂ A₃ B₁ B₂ B₃ : D₀}

/-- The (T1) computation for the braiding `s_{F,G} : F ⊗ G ⇒ G ⊗ F`, with `F_⊙ = φ`, `G_⊙ = ψ`
opaque: `x then (φ ⊗ ψ) then s_⊗ = (s_⊗ ⊙ s_⊗) then x then (ψ ⊗ φ)`, by the naturality of `s_⊗` and
(9a). -/
theorem braiding_sq_hcomp_aux (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃)
    {M₁₂ : Hor A₁ A₃} {N₁₂ : Hor B₁ B₃}
    (φ : Sq (𝟙 A₁) (𝟙 A₃) (M₁ ⊙ M₂) M₁₂) (ψ : Sq (𝟙 B₁) (𝟙 B₃) (N₁ ⊙ N₂) N₁₂) :
    vcomp (gcomp (interchange M₁ N₁ M₂ N₂).hom (tensorG φ ψ)) (tensorBraiding M₁₂ N₁₂).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorBraiding M₁ N₁).hom (tensorBraiding M₂ N₂).hom)
        (gcomp (interchange N₁ M₁ N₂ M₂).hom (tensorG ψ φ))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [DoubleCategory.gcomp_vcomp,
    tensorG_braiding_naturality φ ψ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorBraiding_interchange, DoubleCategory.vcomp_gcomp]

/-- The (T2) computation for the braiding, with `F_U = φ`, `G_U = ψ` opaque (naturality of `s_⊗`
and (9b)). -/
theorem braiding_sq_unit_aux (A B : D₀) {UA : Hor A A} {UB : Hor B B}
    (φ : Sq (𝟙 A) (𝟙 A) (unit A) UA) (ψ : Sq (𝟙 B) (𝟙 B) (unit B) UB) :
    vcomp (gcomp (unitInterchange A B).hom (tensorG φ ψ)) (tensorBraiding UA UB).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (β_ A B).hom) (gcomp (unitInterchange B A).hom (tensorG ψ φ))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [DoubleCategory.gcomp_vcomp,
    tensorG_braiding_naturality φ ψ _ _ (Category.comp_id _) (Category.comp_id _),
    ← DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) _ _
      (Category.comp_id _) (Category.comp_id _),
    tensorBraiding_unitInterchange, DoubleCategory.vcomp_gcomp]

end HelpersBraiding

section Braiding

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
variable (F G : DoubleFunctor K₀ D₀)

omit [MonoidalDoubleCategory.{w, v'} D₀] [SymmetricMonoidalDoubleCategory.{w, v'} D₀] in
/-- The 0-components `β_ (F X) (G X)` of the braiding `s_{F,G}` are natural in vertical
1-morphisms: `braiding_naturality` of `D₀`. -/
theorem braiding_naturality {X Y : K₀} (f : X ⟶ Y) :
    (F.map f ⊗ₘ G.map f) ≫ (β_ (F.obj Y) (G.obj Y)).hom =
      (β_ (F.obj X) (G.obj X)).hom ≫ (G.map f ⊗ₘ F.map f) :=
  BraidedCategory.braiding_naturality (F.map f) (G.map f)

/-- The squares `s_⊗` of the braiding are natural in squares. -/
theorem braiding_sq_naturality {X Y Z W : K₀} {f : X ⟶ Z} {g : Y ⟶ W} {M : Hor X Y} {N : Hor Z W}
    (γ : Sq f g M N) :
    vcomp (tensorSq (F.mapSq γ rfl rfl) (G.mapSq γ rfl rfl) rfl rfl)
        (tensorBraiding (F.mapHor N) (G.mapHor N)).hom
        (braiding_naturality F G f) (braiding_naturality F G g) =
      vcomp (tensorBraiding (F.mapHor M) (G.mapHor M)).hom
        (tensorSq (G.mapSq γ rfl rfl) (F.mapSq γ rfl rfl) rfl rfl) rfl rfl :=
  tensorBraiding_naturality (F.mapSq γ rfl rfl) (G.mapSq γ rfl rfl) _ _ rfl rfl

/-- (T1) for the braiding `s_{F,G} : F ⊗ G ⇒ G ⊗ F`: `(F ⊗ G)_⊙ then s_⊗ = (s_⊗ ⊙ s_⊗) then
(G ⊗ F)_⊙`, with `(F ⊗ G)_⊙ = x then (F_⊙ ⊗ G_⊙)`; this is (9a) after the naturality of `s_⊗`
(`braiding_sq_hcomp_aux`). -/
theorem braiding_sq_hcomp {X Y Z : K₀} (M : Hor X Y) (N : Hor Y Z) :
    vcomp ((tensorObj F G).mapHcomp M N).hom
        (tensorBraiding (F.mapHor (M ⊙ N)) (G.mapHor (M ⊙ N))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (tensorBraiding (F.mapHor M) (G.mapHor M)).hom
          (tensorBraiding (F.mapHor N) (G.mapHor N)).hom)
        ((tensorObj G F).mapHcomp M N).hom (Category.comp_id _) (Category.comp_id _) :=
  braiding_sq_hcomp_aux (F.mapHor M) (G.mapHor M) (F.mapHor N) (G.mapHor N)
    (F.mapHcomp M N).hom (G.mapHcomp M N).hom

/-- (T2) for the braiding: `(F ⊗ G)_U then s_⊗ = U_{β_} then (G ⊗ F)_U`; (9b) after the
naturality of `s_⊗`. -/
theorem braiding_sq_unit (X : K₀) :
    vcomp ((tensorObj F G).mapUnit X).hom
        (tensorBraiding (F.mapHor (unit X)) (G.mapHor (unit X))).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (β_ (F.obj X) (G.obj X)).hom) ((tensorObj G F).mapUnit X).hom
        (Category.comp_id _) (Category.comp_id _) :=
  braiding_sq_unit_aux (F.obj X) (G.obj X) (F.mapUnit X).hom (G.mapUnit X).hom

/-- **(d)** The braiding `s_{F,G} : F ⊗ G ⇒ G ⊗ F` of the pseudomonoid, natural in `F, G : K → D`:
0-components the braidings `β_ (F X) (G X)` of `D₀`, 1-cell components the braiding squares
`s_⊗ = tensorBraiding (F M) (G M)` of `D₁` (item (8)), (T1) `braiding_sq_hcomp` from (9a), (T2)
`braiding_sq_unit` from (9b). The node's `s : ⊗ ⇒ ⊗ ∘ τ` is `braidingTrans`. -/
def braiding : tensorObj F G ⟶ tensorObj G F where
  app X := (β_ (F.obj X) (G.obj X)).hom
  naturality _ _ f := braiding_naturality F G f
  sq M := (tensorBraiding (F.mapHor M) (G.mapHor M)).hom
  sq_naturality γ := braiding_sq_naturality F G γ
  sq_hcomp M N := braiding_sq_hcomp F G M N
  sq_unit X := braiding_sq_unit F G X

@[simp] theorem braiding_app (X : K₀) : (braiding F G).app X = (β_ (F.obj X) (G.obj X)).hom := rfl
@[simp] theorem braiding_sq {X Y : K₀} (M : Hor X Y) :
    (braiding F G).sq M = (tensorBraiding (F.mapHor M) (G.mapHor M)).hom := rfl

instance (X : K₀) : IsIso ((braiding F G).app X) :=
  inferInstanceAs (IsIso (β_ (F.obj X) (G.obj X)).hom)

/-- **(d)** The braiding is an invertible transformation (componentwise). -/
noncomputable def braidingIso : tensorObj F G ≅ tensorObj G F :=
  Transformation.isoOfSqIso (braiding F G) (fun X => β_ (F.obj X) (G.obj X)) (fun _ => rfl)
    (fun M => tensorBraiding (F.mapHor M) (G.mapHor M)) (fun _ => rfl)

@[simp] theorem braidingIso_hom : (braidingIso F G).hom = braiding F G := rfl

end Braiding

section Instance

variable (D₀)

/-- **(d)** The node's braiding `s : ⊗ ⇒ ⊗ ∘ τ`, with source `tensorFunctor` itself: 0-components
`β_ A B`, 1-cell components `tensorBraiding M N` (item (8)), natural by
`tensorBraiding_naturality`, (T1) = (9a) and (T2) = (9b) on the nose (the constraints of `⊗ ∘ τ`
are those of `⊗` at the swapped pairs, the twist having identity constraints). The family
`braiding π₁ π₂ : π₁ ⊗ π₂ ⇒ π₂ ⊗ π₁` has the same components; its source `(π₁, π₂) ∘ ⊗` is
`tensorFunctor` only up to `(π₁, π₂) = 1` (node `lem_double_functor_constructions_axioms` (c)). -/
def braidingTrans : tensorFunctor D₀ ⟶ tensorSwap D₀ where
  app A := (β_ A.1 A.2).hom
  naturality _ _ f := BraidedCategory.braiding_naturality f.1 f.2
  sq M := (tensorBraiding M.1 M.2).hom
  sq_naturality γ := tensorBraiding_naturality γ.1 γ.2 _ _ rfl rfl
  sq_hcomp M N := by
    show vcomp (interchange M.1 M.2 N.1 N.2).hom (tensorBraiding (M.1 ⊙ N.1) (M.2 ⊙ N.2)).hom _ _ =
      vcomp (hcompSq (tensorBraiding M.1 M.2).hom (tensorBraiding N.1 N.2).hom)
        (gcomp (interchange M.2 M.1 N.2 N.1).hom (tensorG (idSq (M.2 ⊙ N.2)) (idSq (M.1 ⊙ N.1))))
        _ _
    rw [tensorG_idSq, DoubleCategory.gcomp_id]
    exact tensorBraiding_interchange M.1 M.2 N.1 N.2
  sq_unit A := by
    show vcomp (unitInterchange A.1 A.2).hom (tensorBraiding (unit A.1) (unit A.2)).hom _ _ =
      vcomp (unitSq (β_ A.1 A.2).hom)
        (gcomp (unitInterchange A.2 A.1).hom (tensorG (idSq (unit A.2)) (idSq (unit A.1)))) _ _
    rw [tensorG_idSq, DoubleCategory.gcomp_id]
    exact tensorBraiding_unitInterchange A.1 A.2

variable {D₀}

@[simp] theorem braidingTrans_app (A : D₀ × D₀) : (braidingTrans D₀).app A = (β_ A.1 A.2).hom := rfl
@[simp] theorem braidingTrans_sq {A B : D₀ × D₀} (M : Hor A B) :
    (braidingTrans D₀).sq M = (tensorBraiding M.1 M.2).hom := rfl

instance (A : D₀ × D₀) : IsIso ((braidingTrans D₀).app A) := inferInstanceAs (IsIso (β_ A.1 A.2).hom)

/-- **(d)** `s` is invertible. -/
noncomputable def braidingTransIso (D₀ : Type u) [Category.{v} D₀] [MonoidalCategory D₀]
    [SymmetricCategory D₀] [DoubleCategory.{w, v'} D₀] [MonoidalDoubleCategory.{w, v'} D₀]
    [SymmetricMonoidalDoubleCategory.{w, v'} D₀] : tensorFunctor D₀ ≅ tensorSwap D₀ :=
  Transformation.isoOfSqIso (braidingTrans D₀) (fun A => β_ A.1 A.2) (fun _ => rfl)
    (fun M => tensorBraiding M.1 M.2) (fun _ => rfl)

@[simp] theorem braidingTransIso_hom : (braidingTransIso D₀).hom = braidingTrans D₀ := rfl

end Instance

section Braided

variable {K₀ : Type u₁} [Category.{v₁} K₀] [DoubleCategory.{w₁, v₁'} K₀]
variable (F G H : DoubleFunctor K₀ D₀)

/-- **(e) The first hexagon**: `a ⊙ s ⊙ a = (s ⊗ 1) ⊙ a ⊙ (1 ⊗ s) : (F ⊗ G) ⊗ H ⇒ G ⊗ (H ⊗ F)`.
Componentwise: `hexagon_forward` of `D₀` and `tensor_hexagon_forward` of `D₁` (item (7)). -/
theorem hexagon_forward :
    assoc F G H ≫ braiding F (tensorObj G H) ≫ assoc G H F =
      tensorHom (braiding F G) (𝟙 H) ≫ assoc G F H ≫ tensorHom (𝟙 G) (braiding F H) := by
  have hA : ∀ X : K₀, (α_ (F.obj X) (G.obj X) (H.obj X)).hom ≫
      ((β_ (F.obj X) (G.obj X ⊗ H.obj X)).hom ≫ (α_ (G.obj X) (H.obj X) (F.obj X)).hom) =
      ((β_ (F.obj X) (G.obj X)).hom ⊗ₘ 𝟙 (H.obj X)) ≫
        ((α_ (G.obj X) (F.obj X) (H.obj X)).hom ≫
          (𝟙 (G.obj X) ⊗ₘ (β_ (F.obj X) (H.obj X)).hom)) := by
    intro X
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact BraidedCategory.hexagon_forward _ _ _
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (vcomp (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom
        (vcomp (tensorBraiding (F.mapHor M) (G.mapHor M ⊗ₕ H.mapHor M)).hom
          (tensorAssociator (G.mapHor M) (H.mapHor M) (F.mapHor M)).hom rfl rfl) rfl rfl) =
    vcomp (tensorSq (tensorBraiding (F.mapHor M) (G.mapHor M)).hom (idSq (H.mapHor M)) rfl rfl)
      (vcomp (tensorAssociator (G.mapHor M) (F.mapHor M) (H.mapHor M)).hom
        (tensorSq (idSq (G.mapHor M)) (tensorBraiding (F.mapHor M) (H.mapHor M)).hom rfl rfl)
        rfl rfl) rfl rfl
  rw [Sq.cast_vcomp,
    ← DoubleCategory.vcomp_assoc (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).hom _ _
      rfl rfl rfl rfl ((Category.assoc _ _ _).trans (hA X)) ((Category.assoc _ _ _).trans (hA Y)),
    ← DoubleCategory.vcomp_assoc (tensorSq (tensorBraiding (F.mapHor M) (G.mapHor M)).hom _ rfl rfl)
      _ _ rfl rfl rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _)]
  exact tensor_hexagon_forward _ _ _ _ _ _ _

/-- **(e) The second hexagon**: `a⁻¹ ⊙ s ⊙ a⁻¹ = (1 ⊗ s) ⊙ a⁻¹ ⊙ (s ⊗ 1) : F ⊗ (G ⊗ H) ⇒
(H ⊗ F) ⊗ G`, with `a⁻¹` the inverse of the invertible transformation `assocIso`. Componentwise:
`hexagon_reverse` of `D₀` and `tensor_hexagon_reverse` of `D₁`. -/
theorem hexagon_reverse :
    (assocIso F G H).inv ≫ braiding (tensorObj F G) H ≫ (assocIso H F G).inv =
      tensorHom (𝟙 F) (braiding G H) ≫ (assocIso F H G).inv ≫ tensorHom (braiding F H) (𝟙 G) := by
  have hA : ∀ X : K₀, inv (α_ (F.obj X) (G.obj X) (H.obj X)).hom ≫
      ((β_ (F.obj X ⊗ G.obj X) (H.obj X)).hom ≫ inv (α_ (H.obj X) (F.obj X) (G.obj X)).hom) =
      (𝟙 (F.obj X) ⊗ₘ (β_ (G.obj X) (H.obj X)).hom) ≫
        (inv (α_ (F.obj X) (H.obj X) (G.obj X)).hom ≫
          ((β_ (F.obj X) (H.obj X)).hom ⊗ₘ 𝟙 (G.obj X))) := by
    intro X
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, IsIso.Iso.inv_hom]
    exact BraidedCategory.hexagon_reverse _ _ _
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (vcomp (Sq.cast (IsIso.Iso.inv_hom (α_ (F.obj X) (G.obj X) (H.obj X))).symm
          (IsIso.Iso.inv_hom (α_ (F.obj Y) (G.obj Y) (H.obj Y))).symm
          (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).inv)
        (vcomp (tensorBraiding (F.mapHor M ⊗ₕ G.mapHor M) (H.mapHor M)).hom
          (Sq.cast (IsIso.Iso.inv_hom (α_ (H.obj X) (F.obj X) (G.obj X))).symm
            (IsIso.Iso.inv_hom (α_ (H.obj Y) (F.obj Y) (G.obj Y))).symm
            (tensorAssociator (H.mapHor M) (F.mapHor M) (G.mapHor M)).inv) rfl rfl)
        rfl rfl) =
    vcomp (tensorSq (idSq (F.mapHor M)) (tensorBraiding (G.mapHor M) (H.mapHor M)).hom rfl rfl)
      (vcomp (Sq.cast (IsIso.Iso.inv_hom (α_ (F.obj X) (H.obj X) (G.obj X))).symm
          (IsIso.Iso.inv_hom (α_ (F.obj Y) (H.obj Y) (G.obj Y))).symm
          (tensorAssociator (F.mapHor M) (H.mapHor M) (G.mapHor M)).inv)
        (tensorSq (tensorBraiding (F.mapHor M) (H.mapHor M)).hom (idSq (G.mapHor M)) rfl rfl)
        rfl rfl) rfl rfl
  rw [Sq.cast_vcomp,
    vcomp_cast_right _ _ (tensorBraiding (F.mapHor M ⊗ₕ G.mapHor M) (H.mapHor M)).hom _ _ _ ?h₁ ?k₁,
    vcomp_cast_left _ _ (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).inv _ _ _ ?h₂ ?k₂,
    vcomp_cast_left _ _ (tensorAssociator (F.mapHor M) (H.mapHor M) (G.mapHor M)).inv _ _ _ ?h₃ ?k₃,
    ← DoubleCategory.vcomp_assoc (tensorAssociator (F.mapHor M) (G.mapHor M) (H.mapHor M)).inv _ _
      rfl rfl _ _ ?h₄ ?k₄,
    ← DoubleCategory.vcomp_assoc
      (tensorSq (idSq (F.mapHor M)) (tensorBraiding (G.mapHor M) (H.mapHor M)).hom rfl rfl) _ _
      rfl rfl _ _ ?h₅ ?k₅]
  · exact tensor_hexagon_reverse _ _ _ _ _ _ _
  all_goals simp only [IsIso.Iso.inv_hom, Category.assoc] at hA ⊢
  all_goals exact hA _

/-- **(e) The symmetry** `s ⊙ s^{sw} = 1_⊗ : F ⊗ G ⇒ F ⊗ G` (the braiding is self-inverse).
Componentwise: `symmetry` of `D₀` and `tensor_symmetry` of `D₁` (item (10)). -/
theorem symmetry : braiding F G ≫ braiding G F = 𝟙 (tensorObj F G) := by
  have hA : ∀ X : K₀, (β_ (F.obj X) (G.obj X)).hom ≫ (β_ (G.obj X) (F.obj X)).hom =
      𝟙 (F.obj X ⊗ G.obj X) := fun X => SymmetricCategory.symmetry _ _
  refine Transformation.ext hA (fun {X Y} M => ?_)
  show Sq.cast (hA X) (hA Y)
      (vcomp (tensorBraiding (F.mapHor M) (G.mapHor M)).hom
        (tensorBraiding (G.mapHor M) (F.mapHor M)).hom rfl rfl) =
    idSq (F.mapHor M ⊗ₕ G.mapHor M)
  rw [Sq.cast_vcomp]
  exact tensor_symmetry _ _

end Braided

end SymmetricMonoidalDoubleCategory

end Cattrace
