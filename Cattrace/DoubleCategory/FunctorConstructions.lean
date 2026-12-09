import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Prod

/-!
# Products and the twist of double functors

DAG node `def_double_functor_constructions`, clause (5), and the clauses of
`lem_double_functor_constructions_axioms` (c) about them. Shulman uses `⊗ × Id`, `Id × ⊗` and the twist
`τ : D × D → D × D` without writing their constraints (Definition 2.9, lines 357-376). With the
projections `π₁ = fst`, `π₂ = snd` and the pairing `(F, G) = pair F G` of `Cattrace.DoubleCategory.Prod`
and the composite `comp` of `Cattrace.DoubleCategory.Functor`:

* `DoubleFunctor.prod F G`, the product `F × G : D × D' → E × E'`, is **defined** as the node says,
  `(F ∘ π₁, G ∘ π₂) = pair (fst.comp F) (snd.comp G)`; so `prod_eq_pair` is `rfl`, and its
  constraints are the pairs `(F_U, G_U)`, `(F_⊙, G_⊙)` (`prod_mapUnit`, `prod_mapHcomp`), its action
  on squares the pair of the actions (`prod_mapSq`), its underlying functor Mathlib's `Functor.prod`.
* `DoubleFunctor.twist D₀ E₀`, the twist `τ : D × E → E × D`, is **defined** as `(π₂, π₁) = pair snd fst`;
  its constraints are identities (`twist_mapUnit`, `twist_mapHcomp`), its underlying functor Mathlib's
  `Prod.swap`, and `τ ∘ τ` is the identity on objects, vertical 1-morphisms, horizontal 1-cells,
  squares and constraints (`twist_comp_twist_*`).

The remaining clause of the axioms node, `τ ∘ τ = 1_{D × D}` as an equality of double functors *with
constraints*, needs an extensionality principle for `DoubleFunctor` (the fields `mapSq`, `mapUnit`,
`mapHcomp` live over `toFunctor`), which no module states yet; the pointwise statements here are its
content. Everything is componentwise, by `rfl` or `GlobularIso.ext`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄

open CategoryTheory

namespace Cattrace.DoubleFunctor

open DoubleCategory DoubleCategoryStruct

section Prod

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {D₀' : Type u₃} [Category.{v₃} D₀'] [DoubleCategory.{w₃, v₃'} D₀']
  {E₀' : Type u₄} [Category.{v₄} E₀'] [DoubleCategory.{w₄, v₄'} E₀']

/-- The unit constraint of a composite, `(G ∘ F)_U = G_U then G(F_U)` (`DoubleFunctor.comp`). -/
theorem comp_mapUnit {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
    (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) (A : D₀) :
    (F.comp G).mapUnit A = (G.mapUnit (F.obj A)).trans (G.mapGlobularIso (F.mapUnit A)) := rfl

/-- The composition constraint of a composite, `(G ∘ F)_⊙ = G_⊙ then G(F_⊙)` (`DoubleFunctor.comp`). -/
theorem comp_mapHcomp {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
    (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B C : D₀} (M : Hor A B) (N : Hor B C) :
    (F.comp G).mapHcomp M N =
      (G.mapHcomp (F.mapHor M) (F.mapHor N)).trans (G.mapGlobularIso (F.mapHcomp M N)) := rfl

/-- The product `F × G : D × D' → E × E'` of double functors `F : D → E`, `G : D' → E'` (node
`def_double_functor_constructions` (5)): the pairing `(F ∘ π₁, G ∘ π₂)`. Componentwise on everything,
with constraints `(F_U, G_U)` and `(F_⊙, G_⊙)` (`prod_mapUnit`, `prod_mapHcomp`); Shulman's `⊗ × Id`
and `Id × ⊗` (Definition 2.9, line 361) are `prod ⊗ (id D₀)` and `prod (id D₀) ⊗` up to the
bracketing of `D × D × D`. -/
def prod (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor D₀' E₀') :
    DoubleFunctor (D₀ × D₀') (E₀ × E₀') :=
  pair ((fst D₀ D₀').comp F) ((snd D₀ D₀').comp G)

variable (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor D₀' E₀')

/-- `F × G = (F ∘ π₁, G ∘ π₂)` (clause (c) of the axioms node), by definition. -/
theorem prod_eq_pair : F.prod G = pair ((fst D₀ D₀').comp F) ((snd D₀ D₀').comp G) := rfl

@[simp] theorem prod_obj (A : D₀ × D₀') : (F.prod G).obj A = (F.obj A.1, G.obj A.2) := rfl

@[simp] theorem prod_map {A B : D₀ × D₀'} (f : A ⟶ B) :
    (F.prod G).map f = (F.map f.1, G.map f.2) := rfl

/-- The underlying functor of `F × G` is Mathlib's product functor. -/
theorem prod_toFunctor : (F.prod G).toFunctor = F.toFunctor.prod G.toFunctor := rfl

@[simp] theorem prod_mapHor {A B : D₀ × D₀'} (M : Hor A B) :
    (F.prod G).mapHor M = (F.mapHor M.1, G.mapHor M.2) := rfl

/-- `F × G` on a square: the pair of the images, each over the projected boundary. -/
@[simp] theorem prod_mapSq {A B C D : D₀ × D₀'} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) {f' : (F.prod G).obj A ⟶ (F.prod G).obj C}
    {g' : (F.prod G).obj B ⟶ (F.prod G).obj D} (hf : (F.prod G).map f = f')
    (hg : (F.prod G).map g = g') :
    (F.prod G).mapSq α hf hg =
      (F.mapSq α.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg),
        G.mapSq α.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg)) := rfl

/-- The unit constraint of `F ∘ π₁` is that of `F` at the first component (the projection has identity
constraints and `F` of an identity square is the identity). -/
theorem comp_fst_mapUnit (A : D₀ × D₀') : ((fst D₀ D₀').comp F).mapUnit A = F.mapUnit A.1 :=
  GlobularIso.ext (by
    show gcomp (F.mapUnit A.1).hom (F.mapG (GlobularIso.refl _).hom) = _
    rw [GlobularIso.refl_hom, F.mapG_idSq, gcomp_id])

theorem comp_snd_mapUnit (A : D₀ × D₀') : ((snd D₀ D₀').comp G).mapUnit A = G.mapUnit A.2 :=
  GlobularIso.ext (by
    show gcomp (G.mapUnit A.2).hom (G.mapG (GlobularIso.refl _).hom) = _
    rw [GlobularIso.refl_hom, G.mapG_idSq, gcomp_id])

theorem comp_fst_mapHcomp {A B C : D₀ × D₀'} (M : Hor A B) (N : Hor B C) :
    ((fst D₀ D₀').comp F).mapHcomp M N = F.mapHcomp M.1 N.1 :=
  GlobularIso.ext (by
    show gcomp (F.mapHcomp M.1 N.1).hom (F.mapG (GlobularIso.refl _).hom) = _
    rw [GlobularIso.refl_hom, F.mapG_idSq, gcomp_id])

theorem comp_snd_mapHcomp {A B C : D₀ × D₀'} (M : Hor A B) (N : Hor B C) :
    ((snd D₀ D₀').comp G).mapHcomp M N = G.mapHcomp M.2 N.2 :=
  GlobularIso.ext (by
    show gcomp (G.mapHcomp M.2 N.2).hom (G.mapG (GlobularIso.refl _).hom) = _
    rw [GlobularIso.refl_hom, G.mapG_idSq, gcomp_id])

/-- The unit constraint of `F × G` is the pair `(F_U, G_U)` (clause (5) of the node). -/
@[simp] theorem prod_mapUnit (A : D₀ × D₀') :
    (F.prod G).mapUnit A = GlobularIso.prod (F.mapUnit A.1) (G.mapUnit A.2) :=
  GlobularIso.ext (Prod.ext
    (by
      show gcomp (F.mapUnit A.1).hom
        (F.mapG (GlobularIso.refl (DoubleCategoryStruct.unit A.1)).hom) = (F.mapUnit A.1).hom
      rw [GlobularIso.refl_hom, F.mapG_idSq, gcomp_id])
    (by
      show gcomp (G.mapUnit A.2).hom
        (G.mapG (GlobularIso.refl (DoubleCategoryStruct.unit A.2)).hom) = (G.mapUnit A.2).hom
      rw [GlobularIso.refl_hom, G.mapG_idSq, gcomp_id]))

/-- The composition constraint of `F × G` is the pair `(F_⊙, G_⊙)` (clause (5) of the node). -/
@[simp] theorem prod_mapHcomp {A B C : D₀ × D₀'} (M : Hor A B) (N : Hor B C) :
    (F.prod G).mapHcomp M N = GlobularIso.prod (F.mapHcomp M.1 N.1) (G.mapHcomp M.2 N.2) :=
  GlobularIso.ext (Prod.ext
    (by
      show gcomp (F.mapHcomp M.1 N.1).hom (F.mapG (GlobularIso.refl (M.1 ⊙ N.1)).hom) =
        (F.mapHcomp M.1 N.1).hom
      rw [GlobularIso.refl_hom, F.mapG_idSq, gcomp_id])
    (by
      show gcomp (G.mapHcomp M.2 N.2).hom (G.mapG (GlobularIso.refl (M.2 ⊙ N.2)).hom) =
        (G.mapHcomp M.2 N.2).hom
      rw [GlobularIso.refl_hom, G.mapG_idSq, gcomp_id]))

end Prod

section Twist

variable (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  (E₀ : Type u₂) [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- The twist `τ : D × E → E × D`, `(A, B) ↦ (B, A)` (node `def_double_functor_constructions` (5);
Shulman's `τ : D × D ≅ D × D`, Definition 2.9, line 371): the pairing `(π₂, π₁)`, with identity
constraints (`twist_mapUnit`, `twist_mapHcomp`) and Mathlib's `Prod.swap` as underlying functor. -/
def twist : DoubleFunctor (D₀ × E₀) (E₀ × D₀) := pair (snd D₀ E₀) (fst D₀ E₀)

/-- `τ = (π₂, π₁)` (clause (c) of the axioms node), by definition. -/
theorem twist_eq_pair : twist D₀ E₀ = pair (snd D₀ E₀) (fst D₀ E₀) := rfl

variable {D₀ E₀}

@[simp] theorem twist_obj (A : D₀ × E₀) : (twist D₀ E₀).obj A = (A.2, A.1) := rfl

@[simp] theorem twist_map {A B : D₀ × E₀} (f : A ⟶ B) : (twist D₀ E₀).map f = (f.2, f.1) := rfl

/-- The underlying functor of the twist is Mathlib's `Prod.swap`. -/
theorem twist_toFunctor : (twist D₀ E₀).toFunctor = CategoryTheory.Prod.swap D₀ E₀ := rfl

@[simp] theorem twist_mapHor {A B : D₀ × E₀} (M : Hor A B) : (twist D₀ E₀).mapHor M = (M.2, M.1) :=
  rfl

/-- The twist on a square over the literal boundary: the swapped pair. -/
@[simp] theorem twist_mapSq {A B C D : D₀ × E₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) : (twist D₀ E₀).mapSq α rfl rfl = (α.2, α.1) := rfl

/-- The unit constraint of the twist is the identity. -/
@[simp] theorem twist_mapUnit (A : D₀ × E₀) :
    (twist D₀ E₀).mapUnit A = GlobularIso.refl (unit ((twist D₀ E₀).obj A)) := rfl

/-- The composition constraint of the twist is the identity. -/
@[simp] theorem twist_mapHcomp {A B C : D₀ × E₀} (M : Hor A B) (N : Hor B C) :
    (twist D₀ E₀).mapHcomp M N = GlobularIso.refl _ := rfl

/-! `τ ∘ τ = 1_{D × E}` (clause (c) of the axioms node), pointwise: on objects, vertical 1-morphisms,
horizontal 1-cells and squares the composite is the identity on the nose (`Prod` eta), and its
constraints are identities. -/

theorem twist_comp_twist_obj (A : D₀ × E₀) : ((twist D₀ E₀).comp (twist E₀ D₀)).obj A = A := rfl

theorem twist_comp_twist_map {A B : D₀ × E₀} (f : A ⟶ B) :
    ((twist D₀ E₀).comp (twist E₀ D₀)).map f = f := rfl

theorem twist_comp_twist_mapHor {A B : D₀ × E₀} (M : Hor A B) :
    ((twist D₀ E₀).comp (twist E₀ D₀)).mapHor M = M := rfl

theorem twist_comp_twist_mapSq {A B C D : D₀ × E₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B}
    {N : Hor C D} (α : Sq f g M N) : ((twist D₀ E₀).comp (twist E₀ D₀)).mapSq α rfl rfl = α := rfl

theorem twist_comp_twist_mapUnit (A : D₀ × E₀) :
    ((twist D₀ E₀).comp (twist E₀ D₀)).mapUnit A = GlobularIso.refl (unit A) :=
  GlobularIso.ext (by
    show gcomp (idSq (unit A)) (idSq (unit A)) = idSq (unit A)
    exact gcomp_id _)

theorem twist_comp_twist_mapHcomp {A B C : D₀ × E₀} (M : Hor A B) (N : Hor B C) :
    ((twist D₀ E₀).comp (twist E₀ D₀)).mapHcomp M N = GlobularIso.refl (M ⊙ N) :=
  GlobularIso.ext (by
    show gcomp (idSq (M ⊙ N)) (idSq (M ⊙ N)) = idSq (M ⊙ N)
    exact gcomp_id _)

end Twist

end Cattrace.DoubleFunctor
