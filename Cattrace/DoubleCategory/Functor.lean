import Cattrace.DoubleCategory.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Const
import Cattrace.DoubleCategory.UnitorsEqual

/-!
# (Pseudo double) functors between double categories

DAG node `def_double_functor`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.7
(lines 284-297): a functor `F : D → E` consists of functors `F₀ : D₀ → E₀` and `F₁ : D₁ → E₁` with
`S ∘ F₁ = F₀ ∘ S` and `T ∘ F₁ = F₀ ∘ T`, and natural transformations `F_⊙ : F₁M ⊙ F₁N → F₁(M ⊙ N)`
and `F_U : U_{F₀A} → F₁(U_A)` whose components are globular isomorphisms, satisfying "the usual
coherence axioms for a monoidal functor or pseudofunctor" (Mac Lane XI.2). Double categories,
functors and transformations form a strict 2-category `Dbl` (line 346).

## Conventions

* The indexed presentation of `Cattrace.DoubleCategory.Basic`: `F₀` is a Mathlib functor
  `D₀ ⥤ E₀` (the parent `toFunctor`), `F₁` is `mapHor` on horizontal 1-cells and `mapSq` on squares,
  and the equations `S ∘ F₁ = F₀ ∘ S`, `T ∘ F₁ = F₀ ∘ T` are the types: a square over `(f, g)` goes
  to a square over `(F f, F g)`.
* **Boundaries.** `F (𝟙 A) = 𝟙 (F A)` and `F (f ≫ g) = F f ≫ F g` hold only propositionally, so, as
  `vcomp` of `Basic.lean` takes the boundary of a composite as an argument, `mapSq` takes the
  boundary of the image as an argument with the proofs that it is the image:
  `mapSq α (hf : F.map f = f') (hg : F.map g = g') : Sq f' g' (F M) (F N)`; the image with the
  literal boundary is `mapSq α rfl rfl`, and `mapSq α hf hg` is its transport along `hf`, `hg`:
  `mapSq α rfl rfl` followed by an identity square over the boundary `(f', g')`
  (`DoubleFunctor.mapSq_eq_vcomp_idSq`, proved by `subst`). Every axiom is then an equation in one
  type `Sq f g M N`, without a cast.
* **Direction of the constraints.** `F_⊙ : F M ⊙ F N → F (M ⊙ N)` and `F_U : U_{F A} → F (U_A)` are
  Shulman's (line 290); they are `GlobularIso`s, so both directions are available. Mathlib's
  pseudofunctor `H(F)` (node `shulman_symmetric_4_1`) has `mapComp = F_⊙⁻¹` and `mapId = F_U⁻¹`, and
  for `F = ⊗` of a monoidal double category `F_⊙` is the interchange `x` and `F_U` is `u`
  (node `lem_monoidal_double_category_pseudomonoid`).
* Composition is diagrammatic (`M ⊙ N = M then N`, `vcomp α β _ _ = α then β`), as in `Basic.lean`.
* The name is `Cattrace.DoubleFunctor`, not the node's proposal `Cattrace.DoubleCategory.Functor`,
  so that it never collides with `CategoryTheory.Functor` when both namespaces are open.

The identity double functor and the composite of two double functors, with the constraints
`(G ∘ F)_U = G_U then G(F_U)` and `(G ∘ F)_⊙ = G_⊙ then G(F_⊙)` (componentwise composition in
`Dbl`, line 346), follow in this module after the structure.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃

open CategoryTheory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

/-- A (pseudo double) functor `F : D → E` between double categories (Shulman, Definition 2.7,
lines 284-297), in the indexed presentation: a functor `toFunctor : D₀ ⥤ E₀` on objects and vertical
1-morphisms (`F₀`), the action `mapHor` on horizontal 1-cells and `mapSq` on squares (`F₁`, a
functor `D₁ → E₁` by `mapSq_id`, `mapSq_vcomp`, compatible with `S`, `T` by its type), the
globular isomorphisms `F_U = mapUnit` and `F_⊙ = mapHcomp`, natural in vertical 1-morphisms and
in squares (`mapUnit_naturality`, `mapHcomp_naturality`: `F_U`, `F_⊙` are natural transformations),
and the three coherence axioms of a pseudofunctor (`map_associator`, `map_leftUnitor`,
`map_rightUnitor`; Mac Lane XI.2, Mathlib's `map₂_associator`, `map₂_leftUnitor`,
`map₂_rightUnitor` with the constraints inverted). -/
structure DoubleFunctor (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
    (E₀ : Type u₂) [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] extends
    CategoryTheory.Functor D₀ E₀ where
  /-- `F₁` on horizontal 1-cells: `F M : F A ⇸ F B` for `M : A ⇸ B` (`S ∘ F₁ = F₀ ∘ S`,
  `T ∘ F₁ = F₀ ∘ T`, line 287, is the type). -/
  mapHor : ∀ {A B : D₀}, Hor A B → Hor (obj A) (obj B)
  /-- `F₁` on squares: a square `α : M → N` over `(f, g)` goes to a square `F α : F M → F N` over
  `(F f, F g)` (line 287), given here over any boundary `(f', g')` with proofs `F f = f'`,
  `F g = g'` (module docstring, "Boundaries"); the literal image is `mapSq α rfl rfl`. -/
  mapSq : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D},
    Sq f g M N → ∀ {f' : obj A ⟶ obj C} {g' : obj B ⟶ obj D}, map f = f' → map g = g' →
    Sq f' g' (mapHor M) (mapHor N)
  /-- `F₁` is a functor (line 286): it preserves identity squares, `F(1_M) = 1_{F M}` (over
  `(𝟙 (F A), 𝟙 (F B))`, through `F (𝟙 A) = 𝟙 (F A)`). -/
  mapSq_id : ∀ {A B : D₀} (M : Hor A B),
    mapSq (idSq M) (map_id A) (map_id B) = idSq (mapHor M)
  /-- `F₁` is a functor: it preserves vertical composition, `F(α then β) = F α then F β`, stated
  for any boundaries `f'' = f ≫ f'`, `g'' = g ≫ g'` of the composite in `D` and `f''' = F f''`,
  `g''' = F g''` of its image (both sides are squares over `(f''', g''')`). -/
  mapSq_vcomp : ∀ {A B C D E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f'' : A ⟶ E} {g'' : B ⟶ F} {M : Hor A B} {N : Hor C D} {P : Hor E F}
    (α : Sq f g M N) (β : Sq f' g' N P) (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    {f''' : obj A ⟶ obj E} {g''' : obj B ⟶ obj F} (h : map f'' = f''') (k : map g'' = g'''),
    mapSq (vcomp α β hf hg) h k =
      vcomp (mapSq α rfl rfl) (mapSq β rfl rfl)
        ((map_comp f f').symm.trans ((congrArg map hf).trans h))
        ((map_comp g g').symm.trans ((congrArg map hg).trans k))
  /-- The unit constraint `F_U : U_{F A} → F(U_A)` (line 290), a globular isomorphism. -/
  mapUnit : ∀ A : D₀, GlobularIso (unit (obj A)) (mapHor (unit A))
  /-- The composition constraint `F_⊙ : F M ⊙ F N → F(M ⊙ N)` (line 289), a globular isomorphism;
  for `F = ⊗` it is the interchange `x`, and its inverse is Mathlib's `mapComp` of `H(F)`. -/
  mapHcomp : ∀ {A B C : D₀} (M : Hor A B) (N : Hor B C),
    GlobularIso (hcomp (mapHor M) (mapHor N)) (mapHor (hcomp M N))
  /-- `F_U` is a natural transformation `U_{F₀(-)} → F₁(U_{(-)})` (line 290): for `f : A ⟶ B`,
  `U_{F f} then F_U = F_U then F(U_f)`, both sides squares over `(F f, F f)`. -/
  mapUnit_naturality : ∀ {A B : D₀} (f : A ⟶ B),
    vcomp (unitSq (map f)) (mapUnit B).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapUnit A).hom (mapSq (unitSq f) rfl rfl) (Category.id_comp _) (Category.id_comp _)
  /-- `F_⊙` is a natural transformation `F₁(-) ⊙ F₁(-) → F₁(- ⊙ -)` (line 289): for squares
  `α : Sq f g M M'`, `β : Sq g h N N'`, `(F α ⊙ F β) then F_⊙ = F_⊙ then F(α ⊙ β)`, both sides
  squares over `(F f, F h)`. -/
  mapHcomp_naturality : ∀ {A B C A' B' C' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {M : Hor A B} {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'}
    (α : Sq f g M M') (β : Sq g h N N'),
    vcomp (hcompSq (mapSq α rfl rfl) (mapSq β rfl rfl)) (mapHcomp M' N').hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapHcomp M N).hom (mapSq (hcompSq α β) rfl rfl)
        (Category.id_comp _) (Category.id_comp _)
  /-- Associativity (Mac Lane XI.2; Mathlib's `map₂_associator` inverted):
  `(F_⊙ ⊙ 1_{F P}) then F_⊙ then F(a_{M,N,P}) = a_{F M, F N, F P} then (1_{F M} ⊙ F_⊙) then F_⊙`,
  globular squares `(F M ⊙ F N) ⊙ F P → F(M ⊙ (N ⊙ P))`. -/
  map_associator : ∀ {A B C D : D₀} (M : Hor A B) (N : Hor B C) (P : Hor C D),
    gcomp (hcompSq (mapHcomp M N).hom (idSq (mapHor P)))
        (gcomp (mapHcomp (hcomp M N) P).hom
          (mapSq (associator M N P).hom (map_id A) (map_id D))) =
      gcomp (associator (mapHor M) (mapHor N) (mapHor P)).hom
        (gcomp (hcompSq (idSq (mapHor M)) (mapHcomp N P).hom) (mapHcomp M (hcomp N P)).hom)
  /-- Left unit (Mathlib's `map₂_leftUnitor` inverted): `(F_U ⊙ 1_{F M}) then F_⊙ then F(l_M) =
  l_{F M}`, globular squares `U_{F A} ⊙ F M → F M`. -/
  map_leftUnitor : ∀ {A B : D₀} (M : Hor A B),
    gcomp (hcompSq (mapUnit A).hom (idSq (mapHor M)))
        (gcomp (mapHcomp (unit A) M).hom (mapSq (leftUnitor M).hom (map_id A) (map_id B))) =
      (leftUnitor (mapHor M)).hom
  /-- Right unit (Mathlib's `map₂_rightUnitor` inverted): `(1_{F M} ⊙ F_U) then F_⊙ then F(r_M) =
  r_{F M}`, globular squares `F M ⊙ U_{F B} → F M`. -/
  map_rightUnitor : ∀ {A B : D₀} (M : Hor A B),
    gcomp (hcompSq (idSq (mapHor M)) (mapUnit B).hom)
        (gcomp (mapHcomp M (unit B)).hom (mapSq (rightUnitor M).hom (map_id A) (map_id B))) =
      (rightUnitor (mapHor M)).hom


namespace DoubleFunctor

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] (F : DoubleFunctor D₀ E₀)

/-- `mapSq_vcomp` at arbitrary boundaries of the two factors: `F(α then β) = F α then F β` whatever
proofs `h₁ : F f = a`, `h₂ : F f' = b`, `h₃ : a ≫ b = c`, `h : F f'' = c` present the boundaries
(by `subst`, since the boundaries are determined by the proofs). -/
theorem mapSq_vcomp' {A B C D E G : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ G}
    {f'' : A ⟶ E} {g'' : B ⟶ G} {M : Hor A B} {N : Hor C D} {P : Hor E G}
    (α : Sq f g M N) (β : Sq f' g' N P) (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    {a : F.obj A ⟶ F.obj C} {b : F.obj B ⟶ F.obj D} {a' : F.obj C ⟶ F.obj E}
    {b' : F.obj D ⟶ F.obj G} {c : F.obj A ⟶ F.obj E} {d : F.obj B ⟶ F.obj G}
    (h₁ : F.map f = a) (k₁ : F.map g = b) (h₂ : F.map f' = a') (k₂ : F.map g' = b')
    (h₃ : a ≫ a' = c) (k₃ : b ≫ b' = d) (h : F.map f'' = c) (k : F.map g'' = d) :
    F.mapSq (vcomp α β hf hg) h k = vcomp (F.mapSq α h₁ k₁) (F.mapSq β h₂ k₂) h₃ k₃ := by
  subst h₁ k₁ h₂ k₂ h₃ k₃
  exact F.mapSq_vcomp α β hf hg h k

/-- `mapSq α hf hg` is the transport of `mapSq α rfl rfl` along the boundary equalities, realized as
in `Basic.lean` by a vertical composite with an identity square (module docstring, "Boundaries"). -/
theorem mapSq_eq_vcomp_idSq {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) {f' : F.obj A ⟶ F.obj C} {g' : F.obj B ⟶ F.obj D}
    (hf : F.map f = f') (hg : F.map g = g') :
    F.mapSq α hf hg =
      vcomp (F.mapSq α rfl rfl) (idSq (F.mapHor N))
        ((Category.comp_id _).trans hf) ((Category.comp_id _).trans hg) := by
  subst hf hg
  exact (DoubleCategory.vcomp_id _).symm

/-- A double functor sends a globular isomorphism `e : M ≅ N` to the globular isomorphism
`F e : F M ≅ F N` (its squares `F(e.hom)`, `F(e.inv)` over `(𝟙 (F A), 𝟙 (F B))`, through
`F(𝟙) = 𝟙`); used for `F(F'_U)`, `F(F'_⊙)` in composites and for Shulman's Lemma 3.18. -/
def mapGlobularIso {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    GlobularIso (F.mapHor M) (F.mapHor N) where
  hom := F.mapSq e.hom (F.map_id A) (F.map_id B)
  inv := F.mapSq e.inv (F.map_id A) (F.map_id B)
  hom_inv_id := by
    rw [gcomp, ← F.mapSq_vcomp' e.hom e.inv (Category.id_comp _) (Category.id_comp _)
      (F.map_id A) (F.map_id B) (F.map_id A) (F.map_id B) (Category.id_comp _)
      (Category.id_comp _) (F.map_id A) (F.map_id B)]
    exact (congrArg (fun x => F.mapSq x (F.map_id A) (F.map_id B)) e.hom_inv_id).trans
      (F.mapSq_id M)
  inv_hom_id := by
    rw [gcomp, ← F.mapSq_vcomp' e.inv e.hom (Category.id_comp _) (Category.id_comp _)
      (F.map_id A) (F.map_id B) (F.map_id A) (F.map_id B) (Category.id_comp _)
      (Category.id_comp _) (F.map_id A) (F.map_id B)]
    exact (congrArg (fun x => F.mapSq x (F.map_id A) (F.map_id B)) e.inv_hom_id).trans
      (F.mapSq_id N)


/-- `mapUnit_naturality` at an arbitrary boundary `a` with `h : F f = a` (by `subst`). -/
theorem mapUnit_naturality' {A B : D₀} (f : A ⟶ B) {a : F.obj A ⟶ F.obj B} (h : F.map f = a) :
    vcomp (unitSq a) (F.mapUnit B).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnit A).hom (F.mapSq (unitSq f) h h) (Category.id_comp _) (Category.id_comp _) := by
  subst h
  exact F.mapUnit_naturality f

/-- `mapHcomp_naturality` at arbitrary boundaries `a`, `b`, `c` with `h₁ : F f = a`, `h₂ : F g = b`,
`h₃ : F h = c` (by `subst`). -/
theorem mapHcomp_naturality' {A B C A' B' C' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {M : Hor A B} {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'}
    (α : Sq f g M M') (β : Sq g h N N') {a : F.obj A ⟶ F.obj A'} {b : F.obj B ⟶ F.obj B'}
    {c : F.obj C ⟶ F.obj C'} (h₁ : F.map f = a) (h₂ : F.map g = b) (h₃ : F.map h = c) :
    vcomp (hcompSq (F.mapSq α h₁ h₂) (F.mapSq β h₂ h₃)) (F.mapHcomp M' N').hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapHcomp M N).hom (F.mapSq (hcompSq α β) h₁ h₃)
        (Category.id_comp _) (Category.id_comp _) := by
  subst h₁ h₂ h₃
  exact F.mapHcomp_naturality α β

/-- The image of an identity square over any boundary `(a, b)` presented as `F (𝟙 A) = a`,
`F (𝟙 B) = b` is the identity square transported there (`𝟙 (F A) = a`, `𝟙 (F B) = b`). -/
theorem mapSq_idSq_eq {A B : D₀} (M : Hor A B) {a : F.obj A ⟶ F.obj A} {b : F.obj B ⟶ F.obj B}
    (h : F.map (𝟙 A) = a) (k : F.map (𝟙 B) = b) (h' : 𝟙 (F.obj A) = a) (k' : 𝟙 (F.obj B) = b) :
    F.mapSq (idSq M) h k =
      vcomp (idSq (F.mapHor M)) (idSq (F.mapHor M))
        ((Category.id_comp _).trans h') ((Category.id_comp _).trans k') := by
  subst h' k'
  exact (F.mapSq_id M).trans (DoubleCategory.vcomp_id _).symm

/-- `F` on globular squares: `F α : F M → F N` over `(𝟙 (F A), 𝟙 (F B))` for `α : M → N` over
`(𝟙 A, 𝟙 B)` (the action of the pseudofunctor `H(F)` on 2-cells, node `shulman_symmetric_4_1`). -/
def mapG {A B : D₀} {M N : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) :
    Sq (𝟙 (F.obj A)) (𝟙 (F.obj B)) (F.mapHor M) (F.mapHor N) :=
  F.mapSq α (F.map_id A) (F.map_id B)

@[simp] theorem mapG_idSq {A B : D₀} (M : Hor A B) : F.mapG (idSq M) = idSq (F.mapHor M) :=
  F.mapSq_id M

@[simp] theorem mapG_gcomp {A B : D₀} {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N)
    (β : Sq (𝟙 A) (𝟙 B) N P) : F.mapG (gcomp α β) = gcomp (F.mapG α) (F.mapG β) :=
  F.mapSq_vcomp' α β _ _ (F.map_id A) (F.map_id B) (F.map_id A) (F.map_id B)
    (Category.id_comp _) (Category.id_comp _) (F.map_id A) (F.map_id B)

theorem mapGlobularIso_hom {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    (F.mapGlobularIso e).hom = F.mapG e.hom := rfl

theorem mapGlobularIso_inv {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    (F.mapGlobularIso e).inv = F.mapG e.inv := rfl

/-- `F_⊙` is natural in globular squares, in the globular hom-category:
`(F α ⊙ F β) then F_⊙ = F_⊙ then F(α ⊙ β)`. -/
theorem mapG_hcompSq {A B C : D₀} {M M' : Hor A B} {N N' : Hor B C}
    (α : Sq (𝟙 A) (𝟙 B) M M') (β : Sq (𝟙 B) (𝟙 C) N N') :
    gcomp (hcompSq (F.mapG α) (F.mapG β)) (F.mapHcomp M' N').hom =
      gcomp (F.mapHcomp M N).hom (F.mapG (hcompSq α β)) :=
  F.mapHcomp_naturality' α β (F.map_id A) (F.map_id B) (F.map_id C)

end DoubleFunctor

namespace DoubleCategory

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- Reassociation of a square followed by a globular composite, over any boundary of the whole. -/
theorem vcomp_gcomp {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : A ⟶ C} {g' : B ⟶ D}
    {M : Hor A B} {N P Q : Hor C D} (α : Sq f g M N) (β : Sq (𝟙 C) (𝟙 D) N P)
    (γ : Sq (𝟙 C) (𝟙 D) P Q) (h : f ≫ 𝟙 C = f') (k : g ≫ 𝟙 D = g') :
    vcomp α (gcomp β γ) h k =
      vcomp (vcomp α β (Category.comp_id f) (Category.comp_id g)) γ h k :=
  (DoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _).symm

/-- Reassociation of a globular composite followed by a square, over any boundary of the whole. -/
theorem gcomp_vcomp {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : A ⟶ C} {g' : B ⟶ D}
    {M N P : Hor A B} {Q : Hor C D} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P)
    (γ : Sq f g P Q) (h : 𝟙 A ≫ f = f') (k : 𝟙 B ≫ g = g') :
    vcomp (gcomp α β) γ h k =
      vcomp α (vcomp β γ (Category.id_comp f) (Category.id_comp g)) h k :=
  DoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _

end DoubleCategory

namespace DoubleFunctor

/-- The identity double functor `1_D : D → D` (Shulman line 346: `Dbl` is a 2-category), with
identity constraints: `F₀ = 𝟭`, `F M = M`, `F α = α`, `F_U = 1`, `F_⊙ = 1`. -/
def id (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀] : DoubleFunctor D₀ D₀ where
  toFunctor := 𝟭 D₀
  mapHor M := M
  mapSq := by
    intro _ _ _ _ _ _ _ _ α _ _ hf hg
    exact vcomp α (idSq _) ((Category.comp_id _).trans hf) ((Category.comp_id _).trans hg)
  mapSq_id _ := by exact DoubleCategory.vcomp_id _
  mapSq_vcomp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β hf hg _ _ h k
    subst h k
    simp only [DoubleCategory.vcomp_id]
  mapUnit A := GlobularIso.refl _
  mapHcomp M N := GlobularIso.refl _
  mapUnit_naturality f := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
    rfl
  mapHcomp_naturality α β := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
  map_associator M N P := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.gcomp_id,
      DoubleCategory.id_gcomp]
  map_leftUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp,
      DoubleCategory.vcomp_id]
  map_rightUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp,
      DoubleCategory.vcomp_id]


end DoubleFunctor

namespace DoubleCategory

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- The interchange law on globular squares: `(α then α') ⊙ (β then β') = (α ⊙ β) then (α' ⊙ β')`. -/
theorem hcompSq_gcomp {A B C : D₀} {M₁ N₁ P₁ : Hor A B} {M₂ N₂ P₂ : Hor B C}
    (α : Sq (𝟙 A) (𝟙 B) M₁ N₁) (α' : Sq (𝟙 A) (𝟙 B) N₁ P₁) (β : Sq (𝟙 B) (𝟙 C) M₂ N₂)
    (β' : Sq (𝟙 B) (𝟙 C) N₂ P₂) :
    hcompSq (gcomp α α') (gcomp β β') = gcomp (hcompSq α β) (hcompSq α' β') :=
  DoubleCategory.hcompSq_vcomp α β α' β' _ _ _

/-- `(α then α') ⊙ 1_P = (α ⊙ 1_P) then (α' ⊙ 1_P)`. -/
theorem hcompSq_gcomp_idSq {A B C : D₀} {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N)
    (α' : Sq (𝟙 A) (𝟙 B) N P) (Q : Hor B C) :
    hcompSq (gcomp α α') (idSq Q) = gcomp (hcompSq α (idSq Q)) (hcompSq α' (idSq Q)) := by
  rw [← hcompSq_gcomp, gcomp_id]

/-- `1_M ⊙ (β then β') = (1_M ⊙ β) then (1_M ⊙ β')`. -/
theorem hcompSq_idSq_gcomp {A B C : D₀} (M : Hor A B) {N P Q : Hor B C} (β : Sq (𝟙 B) (𝟙 C) N P)
    (β' : Sq (𝟙 B) (𝟙 C) P Q) :
    hcompSq (idSq M) (gcomp β β') = gcomp (hcompSq (idSq M) β) (hcompSq (idSq M) β') := by
  rw [← hcompSq_gcomp, gcomp_id]

end DoubleCategory

namespace DoubleFunctor

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] (F : DoubleFunctor D₀ E₀)

/-- `mapG_hcompSq` with a unit square on the right: `(F α ⊙ 1) then F_⊙ = F_⊙ then F(α ⊙ 1)`. -/
theorem mapG_hcompSq_idSq_right {A B C : D₀} {M M' : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M M')
    (N : Hor B C) :
    gcomp (hcompSq (F.mapG α) (idSq (F.mapHor N))) (F.mapHcomp M' N).hom =
      gcomp (F.mapHcomp M N).hom (F.mapG (hcompSq α (idSq N))) := by
  rw [← F.mapG_idSq N, F.mapG_hcompSq]

/-- `mapG_hcompSq` with a unit square on the left: `(1 ⊙ F β) then F_⊙ = F_⊙ then F(1 ⊙ β)`. -/
theorem mapG_hcompSq_idSq_left {A B C : D₀} (M : Hor A B) {N N' : Hor B C}
    (β : Sq (𝟙 B) (𝟙 C) N N') :
    gcomp (hcompSq (idSq (F.mapHor M)) (F.mapG β)) (F.mapHcomp M N').hom =
      gcomp (F.mapHcomp M N).hom (F.mapG (hcompSq (idSq M) β)) := by
  rw [← F.mapG_idSq M, F.mapG_hcompSq]

/-- `map_associator` with `F(a)` written as `mapG`. -/
theorem map_associator' {A B C D : D₀} (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    gcomp (hcompSq (F.mapHcomp M N).hom (idSq (F.mapHor P)))
        (gcomp (F.mapHcomp (hcomp M N) P).hom (F.mapG (associator M N P).hom)) =
      gcomp (associator (F.mapHor M) (F.mapHor N) (F.mapHor P)).hom
        (gcomp (hcompSq (idSq (F.mapHor M)) (F.mapHcomp N P).hom) (F.mapHcomp M (hcomp N P)).hom) :=
  F.map_associator M N P

/-- `map_leftUnitor` with `F(l)` written as `mapG`. -/
theorem map_leftUnitor' {A B : D₀} (M : Hor A B) :
    gcomp (hcompSq (F.mapUnit A).hom (idSq (F.mapHor M)))
        (gcomp (F.mapHcomp (unit A) M).hom (F.mapG (leftUnitor M).hom)) =
      (leftUnitor (F.mapHor M)).hom :=
  F.map_leftUnitor M

/-- `map_rightUnitor` with `F(r)` written as `mapG`. -/
theorem map_rightUnitor' {A B : D₀} (M : Hor A B) :
    gcomp (hcompSq (idSq (F.mapHor M)) (F.mapUnit B).hom)
        (gcomp (F.mapHcomp M (unit B)).hom (F.mapG (rightUnitor M).hom)) =
      (rightUnitor (F.mapHor M)).hom :=
  F.map_rightUnitor M

variable {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀] (G : DoubleFunctor E₀ K₀)

/-- For a globular square `α`, `G(F α)` taken over `𝟙` through `G(F(𝟙)) = 𝟙` is `G(F α)` with both
functors acting on globular squares (`mapG`); the boundary lemma for composites. -/
theorem mapSq_mapSq_rfl {A B : D₀} {M N : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N)
    (h : G.map (F.map (𝟙 A)) = 𝟙 (G.obj (F.obj A))) (k : G.map (F.map (𝟙 B)) = 𝟙 (G.obj (F.obj B))) :
    G.mapSq (F.mapSq α rfl rfl) h k = G.mapG (F.mapG α) := by
  unfold mapG
  rw [F.mapSq_eq_vcomp_idSq α (F.map_id A) (F.map_id B),
    G.mapSq_vcomp' (F.mapSq α rfl rfl) (idSq _) _ _ h k (G.map_id _) (G.map_id _)
      (Category.id_comp _) (Category.id_comp _) (G.map_id _) (G.map_id _),
    G.mapSq_id, DoubleCategory.vcomp_id]


/-- The composite `G ∘ F : D → K` of double functors (Shulman line 346: composition in `Dbl` is
componentwise): `(G ∘ F)₀ = F₀ ⋙ G₀`, `(G ∘ F) M = G (F M)`, `(G ∘ F) α = G (F α)`, with the
constraints `(G ∘ F)_U = G_U then G(F_U) : U_{G F A} → G(U_{F A}) → G(F(U_A))` and
`(G ∘ F)_⊙ = G_⊙ then G(F_⊙) : G F M ⊙ G F N → G(F M ⊙ F N) → G(F(M ⊙ N))`, the formulas the node
`def_double_functor` leaves implicit. The axioms follow from those of `F` and `G` and the
naturality of `G_U` and `G_⊙` (`mapUnit_naturality`, `mapHcomp_naturality`), by the reassociations
`vcomp_gcomp`, `gcomp_vcomp`, `gcomp_assoc` and the interchange on globular squares. -/
def comp : DoubleFunctor D₀ K₀ where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapHor M := G.mapHor (F.mapHor M)
  mapSq := by
    intro _ _ _ _ _ _ _ _ α _ _ hf hg
    exact G.mapSq (F.mapSq α rfl rfl) hf hg
  mapSq_id := by
    intro A B M
    show G.mapSq (F.mapSq (idSq M) rfl rfl) _ _ = idSq (G.mapHor (F.mapHor M))
    rw [F.mapSq_idSq_eq M rfl rfl (F.map_id A).symm (F.map_id B).symm,
      G.mapSq_vcomp' (idSq _) (idSq _) _ _ (G.map_id _) (G.map_id _) (G.map_id _) (G.map_id _)
        (Category.id_comp _) (Category.id_comp _), G.mapSq_id, DoubleCategory.vcomp_id]
  mapSq_vcomp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β hf hg _ _ h k
    show G.mapSq (F.mapSq (vcomp α β hf hg) rfl rfl) h k =
      vcomp (G.mapSq (F.mapSq α rfl rfl) rfl rfl) (G.mapSq (F.mapSq β rfl rfl) rfl rfl) _ _
    rw [F.mapSq_vcomp α β hf hg rfl rfl]
    exact G.mapSq_vcomp' _ _ _ _ rfl rfl rfl rfl _ _ h k
  mapUnit A := (G.mapUnit (F.obj A)).trans (G.mapGlobularIso (F.mapUnit A))
  mapHcomp M N := (G.mapHcomp (F.mapHor M) (F.mapHor N)).trans (G.mapGlobularIso (F.mapHcomp M N))
  mapUnit_naturality := by
    intro A B f
    show vcomp (unitSq (G.map (F.map f)))
        (gcomp (G.mapUnit (F.obj B)).hom (G.mapSq (F.mapUnit B).hom (G.map_id _) (G.map_id _)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (gcomp (G.mapUnit (F.obj A)).hom (G.mapSq (F.mapUnit A).hom (G.map_id _) (G.map_id _)))
        (G.mapSq (F.mapSq (unitSq f) rfl rfl) rfl rfl) (Category.id_comp _) (Category.id_comp _)
    rw [DoubleCategory.vcomp_gcomp, G.mapUnit_naturality (F.map f),
      DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _) _ _ (Category.id_comp _) (Category.id_comp _),
      ← G.mapSq_vcomp' (unitSq (F.map f)) (F.mapUnit B).hom (Category.comp_id _)
        (Category.comp_id _) rfl rfl (G.map_id _) (G.map_id _) (Category.comp_id _)
        (Category.comp_id _) rfl rfl,
      F.mapUnit_naturality f,
      G.mapSq_vcomp' (F.mapUnit A).hom (F.mapSq (unitSq f) rfl rfl) (Category.id_comp _)
        (Category.id_comp _) (G.map_id _) (G.map_id _) rfl rfl (Category.id_comp _)
        (Category.id_comp _) rfl rfl,
      DoubleCategory.gcomp_vcomp]
  mapHcomp_naturality := by
    intro A B C A' B' C' f g h M N M' N' α β
    show vcomp (hcompSq (G.mapSq (F.mapSq α rfl rfl) rfl rfl) (G.mapSq (F.mapSq β rfl rfl) rfl rfl))
        (gcomp (G.mapHcomp (F.mapHor M') (F.mapHor N')).hom
          (G.mapSq (F.mapHcomp M' N').hom (G.map_id _) (G.map_id _)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (gcomp (G.mapHcomp (F.mapHor M) (F.mapHor N)).hom
          (G.mapSq (F.mapHcomp M N).hom (G.map_id _) (G.map_id _)))
        (G.mapSq (F.mapSq (hcompSq α β) rfl rfl) rfl rfl) (Category.id_comp _) (Category.id_comp _)
    rw [DoubleCategory.vcomp_gcomp, G.mapHcomp_naturality (F.mapSq α rfl rfl) (F.mapSq β rfl rfl),
      DoubleCategory.vcomp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _) _ _ (Category.id_comp _) (Category.id_comp _),
      ← G.mapSq_vcomp' (hcompSq (F.mapSq α rfl rfl) (F.mapSq β rfl rfl)) (F.mapHcomp M' N').hom
        (Category.comp_id _) (Category.comp_id _) rfl rfl (G.map_id _) (G.map_id _)
        (Category.comp_id _) (Category.comp_id _) rfl rfl,
      F.mapHcomp_naturality α β,
      G.mapSq_vcomp' (F.mapHcomp M N).hom (F.mapSq (hcompSq α β) rfl rfl) (Category.id_comp _)
        (Category.id_comp _) (G.map_id _) (G.map_id _) rfl rfl (Category.id_comp _)
        (Category.id_comp _) rfl rfl,
      DoubleCategory.gcomp_vcomp]
  map_associator := by
    intro A B C D M N P
    show gcomp (hcompSq (gcomp (G.mapHcomp (F.mapHor M) (F.mapHor N)).hom
            (G.mapG (F.mapHcomp M N).hom)) (idSq (G.mapHor (F.mapHor P))))
        (gcomp (gcomp (G.mapHcomp (F.mapHor (hcomp M N)) (F.mapHor P)).hom
            (G.mapG (F.mapHcomp (hcomp M N) P).hom))
          (G.mapSq (F.mapSq (associator M N P).hom rfl rfl)
            ((congrArg G.map (F.map_id A)).trans (G.map_id _))
            ((congrArg G.map (F.map_id D)).trans (G.map_id _)))) =
      gcomp (associator (G.mapHor (F.mapHor M)) (G.mapHor (F.mapHor N)) (G.mapHor (F.mapHor P))).hom
        (gcomp (hcompSq (idSq (G.mapHor (F.mapHor M)))
            (gcomp (G.mapHcomp (F.mapHor N) (F.mapHor P)).hom (G.mapG (F.mapHcomp N P).hom)))
          (gcomp (G.mapHcomp (F.mapHor M) (F.mapHor (hcomp N P))).hom
            (G.mapG (F.mapHcomp M (hcomp N P)).hom)))
    rw [mapSq_mapSq_rfl F G, DoubleCategory.hcompSq_gcomp_idSq, DoubleCategory.hcompSq_idSq_gcomp]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← DoubleCategory.gcomp_assoc (hcompSq (G.mapG _) (idSq _)) (G.mapHcomp _ _).hom,
      G.mapG_hcompSq_idSq_right]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← G.mapG_gcomp, ← G.mapG_gcomp, F.map_associator', G.mapG_gcomp, G.mapG_gcomp,
      ← DoubleCategory.gcomp_assoc (G.mapHcomp _ _).hom (G.mapG (associator _ _ _).hom),
      ← DoubleCategory.gcomp_assoc (hcompSq (G.mapHcomp _ _).hom (idSq _)), G.map_associator']
    simp only [DoubleCategory.gcomp_assoc]
    rw [← DoubleCategory.gcomp_assoc (G.mapHcomp _ _).hom (G.mapG (hcompSq (idSq _) _)),
      ← G.mapG_hcompSq_idSq_left]
    simp only [DoubleCategory.gcomp_assoc]
  map_leftUnitor := by
    intro A B M
    show gcomp (hcompSq (gcomp (G.mapUnit (F.obj A)).hom (G.mapG (F.mapUnit A).hom))
          (idSq (G.mapHor (F.mapHor M))))
        (gcomp (gcomp (G.mapHcomp (F.mapHor (unit A)) (F.mapHor M)).hom
            (G.mapG (F.mapHcomp (unit A) M).hom))
          (G.mapSq (F.mapSq (leftUnitor M).hom rfl rfl)
            ((congrArg G.map (F.map_id A)).trans (G.map_id _))
            ((congrArg G.map (F.map_id B)).trans (G.map_id _)))) =
      (leftUnitor (G.mapHor (F.mapHor M))).hom
    rw [mapSq_mapSq_rfl F G, DoubleCategory.hcompSq_gcomp_idSq]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← DoubleCategory.gcomp_assoc (hcompSq (G.mapG _) (idSq _)) (G.mapHcomp _ _).hom,
      G.mapG_hcompSq_idSq_right]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← G.mapG_gcomp, ← G.mapG_gcomp, F.map_leftUnitor']
    exact G.map_leftUnitor' (F.mapHor M)
  map_rightUnitor := by
    intro A B M
    show gcomp (hcompSq (idSq (G.mapHor (F.mapHor M)))
          (gcomp (G.mapUnit (F.obj B)).hom (G.mapG (F.mapUnit B).hom)))
        (gcomp (gcomp (G.mapHcomp (F.mapHor M) (F.mapHor (unit B))).hom
            (G.mapG (F.mapHcomp M (unit B)).hom))
          (G.mapSq (F.mapSq (rightUnitor M).hom rfl rfl)
            ((congrArg G.map (F.map_id A)).trans (G.map_id _))
            ((congrArg G.map (F.map_id B)).trans (G.map_id _)))) =
      (rightUnitor (G.mapHor (F.mapHor M))).hom
    rw [mapSq_mapSq_rfl F G, DoubleCategory.hcompSq_idSq_gcomp]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← DoubleCategory.gcomp_assoc (hcompSq (idSq _) (G.mapG _)) (G.mapHcomp _ _).hom,
      G.mapG_hcompSq_idSq_left]
    simp only [DoubleCategory.gcomp_assoc]
    rw [← G.mapG_gcomp, ← G.mapG_gcomp, F.map_rightUnitor']
    exact G.map_rightUnitor' (F.mapHor M)


end DoubleFunctor

namespace DoubleFunctor

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- The constant double functor `c_I : D → E` at an object `I` of `E` (the composite `I ∘ !` of the
unit `I : * → E` of Shulman's Definition 2.9, lines 357-358, with the terminal functor; used for the
unitors `⊗ ∘ (c_I, 1)`, `⊗ ∘ (1, c_I)` of a monoidal double category and by the nodes
`lem_companion_transport_functorial` (d) and `shulman_symmetric_4_10`): every object to `I`, every
vertical 1-morphism to `𝟙 I`, every horizontal 1-cell to `U_I`, every square to `1_{U_I} = U_{1_I}`,
with `(c_I)_U = 1_{U_I}` and `(c_I)_⊙ = l_{U_I} : U_I ⊙ U_I ≅ U_I`. Its associativity and right-unit
axioms are `l_{U_I} = r_{U_I}` (`DoubleCategory.leftUnitor_unit_eq_rightUnitor_unit`). -/
def const (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀] (I : E₀) :
    DoubleFunctor D₀ E₀ where
  toFunctor := (Functor.const D₀).obj I
  mapHor _ := unit I
  mapSq := by
    intro _ _ _ _ _ _ _ _ _ _ _ hf hg
    exact vcomp (idSq (unit I)) (idSq (unit I)) ((Category.id_comp _).trans hf)
      ((Category.id_comp _).trans hg)
  mapSq_id _ := by exact DoubleCategory.vcomp_id _
  mapSq_vcomp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k
    subst h k
    simp only [DoubleCategory.vcomp_id]
  mapUnit _ := GlobularIso.refl (unit I)
  mapHcomp _ _ := leftUnitor (unit I)
  mapUnit_naturality := by
    intro A B f
    show vcomp (unitSq (𝟙 I)) (idSq (unit I)) _ _ = vcomp (idSq (unit I)) (vcomp (idSq (unit I))
      (idSq (unit I)) _ _) _ _
    rw [DoubleCategory.unitSq_id]
    simp only [DoubleCategory.vcomp_id]
  mapHcomp_naturality := by
    intro A B C A' B' C' f g h M N M' N' α β
    simp only [DoubleCategory.vcomp_id, DoubleCategory.hcompSq_id, DoubleCategory.id_vcomp]
  map_associator := by
    intro A B C D M N P
    show gcomp (hcompSq (leftUnitor (unit I)).hom (idSq (unit I)))
        (gcomp (leftUnitor (unit I)).hom (vcomp (idSq (unit I)) (idSq (unit I)) _ _)) =
      gcomp (associator (unit I) (unit I) (unit I)).hom
        (gcomp (hcompSq (idSq (unit I)) (leftUnitor (unit I)).hom) (leftUnitor (unit I)).hom)
    rw [DoubleCategory.vcomp_id, DoubleCategory.gcomp_id, ← DoubleCategory.gcomp_assoc,
      DoubleCategory.triangle, DoubleCategory.leftUnitor_unit_eq_rightUnitor_unit]
  map_leftUnitor := by
    intro A B M
    show gcomp (hcompSq (idSq (unit I)) (idSq (unit I)))
        (gcomp (leftUnitor (unit I)).hom (vcomp (idSq (unit I)) (idSq (unit I)) _ _)) =
      (leftUnitor (unit I)).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.gcomp_id, DoubleCategory.hcompSq_id,
      DoubleCategory.id_gcomp]
  map_rightUnitor := by
    intro A B M
    show gcomp (hcompSq (idSq (unit I)) (idSq (unit I)))
        (gcomp (leftUnitor (unit I)).hom (vcomp (idSq (unit I)) (idSq (unit I)) _ _)) =
      (rightUnitor (unit I)).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.gcomp_id, DoubleCategory.hcompSq_id,
      DoubleCategory.id_gcomp, DoubleCategory.leftUnitor_unit_eq_rightUnitor_unit]

end DoubleFunctor

end Cattrace
