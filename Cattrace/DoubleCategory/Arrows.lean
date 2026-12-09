import Mathlib.CategoryTheory.Iso
import Cattrace.DoubleCategory.Basic

/-!
# The category of arrows `D₁` of a double category, and boundary transport

Second module of the DAG node `def_double_category` (the first is `Cattrace.DoubleCategory.Basic`).
Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.1
(lines 140-167) defines a double category through its category of arrows `D₁` with the structure
functors `U : D₀ → D₁`, `S, T : D₁ → D₀`, `⊙ : D₁ ×_{D₀} D₁ → D₁` and the equations
`S(U_A) = T(U_A) = A`, `S(M ⊙ N) = S M`, `T(M ⊙ N) = T N` (lines 150-155, in this project's
diagrammatic order). `Cattrace.DoubleCategory.Basic` states the node's indexed presentation instead;
this module recovers Shulman's from it, which is the equivalence of the two presentations that the
node states:

* `Arrows D₀` is `D₁`: its objects are the triples `(A, B, M : A ⇸ B)` (Shulman's 1-cells with their
  source and target, line 177), its morphisms `(f, g, α : Sq f g M N)` (his 2-morphisms with
  `S α = f`, `T α = g`, diagram (2.2), lines 182-190), composed by `vcomp` over the literal boundary;
  the category axioms are `vcomp_id`, `id_vcomp`, `vcomp_assoc` of the class.
* `Arrows.S`, `Arrows.T : Arrows D₀ ⥤ D₀` and `Arrows.U : D₀ ⥤ Arrows D₀` are the structure functors
  (functoriality of `U` is `unitSq_id`, `unitSq_comp`); `ComposablePairs D₀` is the pullback
  `D₁ ×_{D₀} D₁` (pairs `(M : A ⇸ B, N : B ⇸ C)`, line 146-149) with its projections
  `ComposablePairs.first`, `ComposablePairs.second`, and `ComposablePairs.odot` is `⊙` (functoriality
  is `hcompSq_id`, `hcompSq_vcomp`). Shulman's four equations hold by `rfl` (`U_S`, `U_T`, `odot_S`,
  `odot_T`).
* A `GlobularIso` is an isomorphism of `Arrows D₀` over identities (`GlobularIso.toArrowsIso`), and
  the constraint isomorphisms `a`, `l`, `r` are `associatorIso`, `leftUnitorIso`, `rightUnitorIso`
  in `Arrows D₀`, with their naturality in all squares written as equations of `Arrows D₀`
  (`associatorIso_naturality`, ...), the form in which Shulman's "natural isomorphisms" (line 157)
  read in `D₁`.

## Boundary transport

The node's paragraph "BOUNDARY TRANSPORT" asks for `Sq.cast p q : Sq f g M N → Sq f' g' M N`, the
transport of a square along equalities `p : f = f'`, `q : g = g'` of its boundary, with its laws:
`cast rfl rfl = id`, casts compose, cast is injective, and cast commutes with the two compositions
and with `U`. Here it is the derived operation `DoubleCategoryStruct.Sq.cast`, `Eq.rec` along `p` and
`q`, and every law is proved by `subst`. The bridge to the witnessed vertical composition of
`Cattrace.DoubleCategory.Basic` is `vcomp_eq_cast : vcomp α β h k = Sq.cast h k (vcomp α β rfl rfl)` and,
in general, `Sq.cast_vcomp : Sq.cast p q (vcomp α β h k) = vcomp α β (h.trans p) (k.trans q)`; an
equation between squares over boundaries that agree only by a law of `D₀` is stated in either form.
`Arrows.Hom.ext` reduces an equation of morphisms of `D₁` to equations of the boundaries and one
cast equation of squares, which is how an equation stated in `D₁` (Shulman's language) is proved from
the indexed axioms, and conversely.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace

namespace DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

/-- Transport of a square along equalities of its vertical boundary: for `p : f = f'` and
`q : g = g'`, `Sq.cast p q α : Sq f' g' M N` is `α : Sq f g M N` reindexed (the node's "BOUNDARY
TRANSPORT"). Defined by matching on the equalities, so `Sq.cast rfl rfl α` is `α` definitionally. -/
def Sq.cast {A B C D : D₀} {f f' : A ⟶ C} {g g' : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (p : f = f') (q : g = g') (α : Sq f g M N) : Sq f' g' M N :=
  match p, q with
  | rfl, rfl => α

section Cast

variable {A B C D : D₀} {M : Hor A B} {N : Hor C D}

/-- `cast rfl rfl = id`. -/
@[simp] theorem Sq.cast_rfl {f : A ⟶ C} {g : B ⟶ D} (α : Sq f g M N) : Sq.cast rfl rfl α = α := rfl

/-- Casts compose. -/
@[simp] theorem Sq.cast_cast {f f' f'' : A ⟶ C} {g g' g'' : B ⟶ D} (p : f = f') (q : g = g')
    (p' : f' = f'') (q' : g' = g'') (α : Sq f g M N) :
    Sq.cast p' q' (Sq.cast p q α) = Sq.cast (p.trans p') (q.trans q') α := by
  subst p q p' q'; rfl

/-- A cast is heterogeneously equal to its argument. -/
theorem Sq.cast_heq {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g') (α : Sq f g M N) :
    HEq (Sq.cast p q α) α := by
  subst p q; rfl

/-- Cast is injective. -/
theorem Sq.cast_injective {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g')
    {α β : Sq f g M N} (h : Sq.cast p q α = Sq.cast p q β) : α = β := by
  subst p q; exact h

/-- Cast is injective, as an equivalence of equations. -/
@[simp] theorem Sq.cast_inj {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g')
    {α β : Sq f g M N} : Sq.cast p q α = Sq.cast p q β ↔ α = β :=
  ⟨Sq.cast_injective p q, fun h => h ▸ rfl⟩

/-- Moving a cast to the other side of an equation. -/
theorem Sq.cast_eq_iff {f f' : A ⟶ C} {g g' : B ⟶ D} (p : f = f') (q : g = g')
    {α : Sq f g M N} {β : Sq f' g' M N} : Sq.cast p q α = β ↔ α = Sq.cast p.symm q.symm β := by
  subst p q; exact Iff.rfl

/-- Cast commutes with vertical composition: casting a composite re-witnesses its boundary. -/
@[simp] theorem Sq.cast_vcomp {E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f₁ f₂ : A ⟶ E} {g₁ g₂ : B ⟶ F} {P : Hor E F} (p : f₁ = f₂) (q : g₁ = g₂)
    (α : Sq f g M N) (β : Sq f' g' N P) (h : f ≫ f' = f₁) (k : g ≫ g' = g₁) :
    Sq.cast p q (vcomp α β h k) = vcomp α β (h.trans p) (k.trans q) := by
  subst p q h k; rfl

/-- The witnessed vertical composition is the cast of the composite over the literal boundary:
the bridge between the two readings of the node. -/
theorem vcomp_eq_cast {E F : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f'' : A ⟶ E} {g'' : B ⟶ F} {P : Hor E F} (α : Sq f g M N) (β : Sq f' g' N P)
    (h : f ≫ f' = f'') (k : g ≫ g' = g'') :
    vcomp α β h k = Sq.cast h k (vcomp α β rfl rfl) := by
  subst h k; rfl

/-- Cast commutes with the vertical composition of cast factors. -/
theorem vcomp_cast_cast {E F : D₀} {f f₁ : A ⟶ C} {g g₁ : B ⟶ D} {f' f₁' : C ⟶ E} {g' g₁' : D ⟶ F}
    {f'' : A ⟶ E} {g'' : B ⟶ F} {P : Hor E F} (p : f = f₁) (q : g = g₁) (p' : f' = f₁')
    (q' : g' = g₁') (α : Sq f g M N) (β : Sq f' g' N P) (h : f₁ ≫ f₁' = f'') (k : g₁ ≫ g₁' = g'')
    (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp (Sq.cast p q α) (Sq.cast p' q' β) h k = vcomp α β h' k' := by
  subst p q p' q'; rfl

/-- Cast commutes with horizontal composition. -/
@[simp] theorem Sq.cast_hcompSq {A' B' C' : D₀} {f f' : A ⟶ A'} {g g' : B ⟶ B'} {h h' : C ⟶ C'}
    {M : Hor A B} {N : Hor B C} {M' : Hor A' B'} {N' : Hor B' C'} (p : f = f') (q : g = g')
    (r : h = h') (α : Sq f g M M') (β : Sq g h N N') :
    hcompSq (Sq.cast p q α) (Sq.cast q r β) = Sq.cast p r (hcompSq α β) := by
  subst p q r; rfl

/-- Cast commutes with `U`: the cast of `U_f` along `p : f = f'` is `U_{f'}`. -/
@[simp] theorem Sq.cast_unitSq {A B : D₀} {f f' : A ⟶ B} (p : f = f') :
    Sq.cast p p (unitSq f) = unitSq f' := by
  subst p; rfl

end Cast

end DoubleCategoryStruct

namespace DoubleCategory

open DoubleCategoryStruct

/-- Shulman's category of arrows `D₁` (Definition 2.1, line 141), recovered from the indexed
presentation: an object is a horizontal 1-cell `hor : src ⇸ tgt` together with its source and
target (line 177). -/
structure Arrows (D₀ : Type u) [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀] where
  /-- The source `S M`. -/
  src : D₀
  /-- The target `T M`. -/
  tgt : D₀
  /-- The horizontal 1-cell `M : S M ⇸ T M`. -/
  hor : Hor src tgt

namespace Arrows

section Struct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

/-- The object `(A, B, M)` of `D₁` given by `M : A ⇸ B`. -/
abbrev of {A B : D₀} (M : Hor A B) : Arrows D₀ := ⟨A, B, M⟩

/-- A morphism `(f, g, α) : (A, B, M) → (C, D, N)` of `D₁`: a square `α : Sq f g M N` with its
vertical sides `f = S α`, `g = T α` (Shulman's 2-morphism (2.2), lines 182-190). -/
structure Hom (X Y : Arrows D₀) where
  /-- The left side `S α`. -/
  src : X.src ⟶ Y.src
  /-- The right side `T α`. -/
  tgt : X.tgt ⟶ Y.tgt
  /-- The square. -/
  sq : Sq src tgt X.hor Y.hor

/-- Two morphisms of `D₁` are equal when their sides are and their squares agree up to the cast
along the equal sides. -/
theorem Hom.ext {X Y : Arrows D₀} {φ ψ : Hom X Y} (h₁ : φ.src = ψ.src) (h₂ : φ.tgt = ψ.tgt)
    (h₃ : Sq.cast h₁ h₂ φ.sq = ψ.sq) : φ = ψ := by
  obtain ⟨f, g, α⟩ := φ
  obtain ⟨f', g', β⟩ := ψ
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

end Struct

section Category

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- `D₁` is a category (Shulman line 141): composition is `vcomp` over the literal boundary, the
identity of `(A, B, M)` is `(𝟙 A, 𝟙 B, 1_M)`; the axioms are `vcomp_id`, `id_vcomp`, `vcomp_assoc`. -/
instance category : Category (Arrows D₀) where
  Hom := Hom
  id X := ⟨𝟙 X.src, 𝟙 X.tgt, idSq X.hor⟩
  comp φ ψ := ⟨φ.src ≫ ψ.src, φ.tgt ≫ ψ.tgt, vcomp φ.sq ψ.sq rfl rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.id_vcomp _))
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.vcomp_id _))
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (DoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl _ _ rfl rfl))

/-- The morphism `(f, g, α) : of M ⟶ of N` of `D₁` given by a square `α : Sq f g M N`. -/
abbrev homMk {A B C D : D₀} {M : Hor A B} {N : Hor C D} (f : A ⟶ C) (g : B ⟶ D)
    (α : Sq f g M N) : of M ⟶ of N :=
  ⟨f, g, α⟩

@[simp] theorem id_src (X : Arrows D₀) : (𝟙 X : X ⟶ X).src = 𝟙 X.src := rfl
@[simp] theorem id_tgt (X : Arrows D₀) : (𝟙 X : X ⟶ X).tgt = 𝟙 X.tgt := rfl
@[simp] theorem id_sq (X : Arrows D₀) : (𝟙 X : X ⟶ X).sq = idSq X.hor := rfl
@[simp] theorem comp_src {X Y Z : Arrows D₀} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).src = φ.src ≫ ψ.src := rfl
@[simp] theorem comp_tgt {X Y Z : Arrows D₀} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).tgt = φ.tgt ≫ ψ.tgt := rfl
@[simp] theorem comp_sq {X Y Z : Arrows D₀} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).sq = vcomp φ.sq ψ.sq rfl rfl := rfl
@[simp] theorem homMk_src {A B C D : D₀} {M : Hor A B} {N : Hor C D} (f : A ⟶ C) (g : B ⟶ D)
    (α : Sq f g M N) : (homMk f g α).src = f := rfl
@[simp] theorem homMk_tgt {A B C D : D₀} {M : Hor A B} {N : Hor C D} (f : A ⟶ C) (g : B ⟶ D)
    (α : Sq f g M N) : (homMk f g α).tgt = g := rfl
@[simp] theorem homMk_sq {A B C D : D₀} {M : Hor A B} {N : Hor C D} (f : A ⟶ C) (g : B ⟶ D)
    (α : Sq f g M N) : (homMk f g α).sq = α := rfl

/-- The source functor `S : D₁ → D₀` (Shulman line 145). -/
def S : Arrows D₀ ⥤ D₀ where
  obj X := X.src
  map φ := φ.src
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The target functor `T : D₁ → D₀` (Shulman line 145). -/
def T : Arrows D₀ ⥤ D₀ where
  obj X := X.tgt
  map φ := φ.tgt
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit functor `U : D₀ → D₁`, `A ↦ (A, A, U_A)`, `f ↦ (f, f, U_f)` (Shulman lines 144,
215-218); functoriality is `unitSq_id` and `unitSq_comp`. -/
def U : D₀ ⥤ Arrows D₀ where
  obj A := ⟨A, A, unit A⟩
  map f := ⟨f, f, unitSq f⟩
  map_id A := Hom.ext rfl rfl (DoubleCategory.unitSq_id A)
  map_comp _ _ := Hom.ext rfl rfl (DoubleCategory.unitSq_comp rfl)

@[simp] theorem S_obj (X : Arrows D₀) : S.obj X = X.src := rfl
@[simp] theorem S_map {X Y : Arrows D₀} (φ : X ⟶ Y) : S.map φ = φ.src := rfl
@[simp] theorem T_obj (X : Arrows D₀) : T.obj X = X.tgt := rfl
@[simp] theorem T_map {X Y : Arrows D₀} (φ : X ⟶ Y) : T.map φ = φ.tgt := rfl
@[simp] theorem U_obj (A : D₀) : U.obj A = of (unit A) := rfl
@[simp] theorem U_map {A B : D₀} (f : A ⟶ B) : U.map f = homMk f f (unitSq f) := rfl

/-- `S(U_A) = A` (Shulman line 152), as functors: definitional. -/
theorem U_S : U ⋙ S = 𝟭 D₀ := rfl

/-- `T(U_A) = A` (Shulman line 153), as functors: definitional. -/
theorem U_T : U ⋙ T = 𝟭 D₀ := rfl

end Category

end Arrows

/-- The pullback `D₁ ×_{D₀} D₁` over `T` and `S` (Shulman lines 146-149): composable pairs
`(M : left ⇸ mid, N : mid ⇸ right)` of horizontal 1-cells, the domain of `⊙`. -/
structure ComposablePairs (D₀ : Type u) [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀] where
  /-- The source of the first 1-cell. -/
  left : D₀
  /-- The common target of the first and source of the second 1-cell. -/
  mid : D₀
  /-- The target of the second 1-cell. -/
  right : D₀
  /-- The first 1-cell. -/
  fst : Hor left mid
  /-- The second 1-cell. -/
  snd : Hor mid right

namespace ComposablePairs

section Struct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

/-- A morphism of composable pairs: two squares sharing their middle vertical side. -/
structure Hom (X Y : ComposablePairs D₀) where
  /-- The left side. -/
  left : X.left ⟶ Y.left
  /-- The common middle side. -/
  mid : X.mid ⟶ Y.mid
  /-- The right side. -/
  right : X.right ⟶ Y.right
  /-- The first square. -/
  fst : Sq left mid X.fst Y.fst
  /-- The second square. -/
  snd : Sq mid right X.snd Y.snd

/-- Extensionality for morphisms of composable pairs, up to casts along the equal sides. -/
theorem Hom.ext {X Y : ComposablePairs D₀} {φ ψ : Hom X Y} (h₁ : φ.left = ψ.left)
    (h₂ : φ.mid = ψ.mid) (h₃ : φ.right = ψ.right) (h₄ : Sq.cast h₁ h₂ φ.fst = ψ.fst)
    (h₅ : Sq.cast h₂ h₃ φ.snd = ψ.snd) : φ = ψ := by
  obtain ⟨f, g, h, α, β⟩ := φ
  obtain ⟨f', g', h', α', β'⟩ := ψ
  dsimp only at h₁ h₂ h₃ h₄ h₅
  subst h₁ h₂ h₃ h₄ h₅
  rfl

end Struct

section Category

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- `D₁ ×_{D₀} D₁` is a category, componentwise. -/
instance category : Category (ComposablePairs D₀) where
  Hom := Hom
  id X := ⟨𝟙 X.left, 𝟙 X.mid, 𝟙 X.right, idSq X.fst, idSq X.snd⟩
  comp φ ψ := ⟨φ.left ≫ ψ.left, φ.mid ≫ ψ.mid, φ.right ≫ ψ.right,
    vcomp φ.fst ψ.fst rfl rfl, vcomp φ.snd ψ.snd rfl rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.id_vcomp _))
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.id_vcomp _))
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.vcomp_id _))
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.vcomp_id _))
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (DoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl _ _ rfl rfl))
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (DoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl _ _ rfl rfl))

/-- The first projection `D₁ ×_{D₀} D₁ → D₁`. -/
def first : ComposablePairs D₀ ⥤ Arrows D₀ where
  obj X := ⟨X.left, X.mid, X.fst⟩
  map φ := ⟨φ.left, φ.mid, φ.fst⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The second projection `D₁ ×_{D₀} D₁ → D₁`. -/
def second : ComposablePairs D₀ ⥤ Arrows D₀ where
  obj X := ⟨X.mid, X.right, X.snd⟩
  map φ := ⟨φ.mid, φ.right, φ.snd⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pullback condition `T ∘ π₁ = S ∘ π₂` (Shulman lines 148-149): definitional. -/
theorem first_T : first ⋙ Arrows.T = (second ⋙ Arrows.S : ComposablePairs D₀ ⥤ D₀) := rfl

/-- The horizontal composition functor `⊙ : D₁ ×_{D₀} D₁ → D₁` (Shulman line 146), `(M, N) ↦ M ⊙ N`
on objects and `(α, β) ↦ α ⊙ₘ β` on morphisms; functoriality is `hcompSq_id` and `hcompSq_vcomp`
(the interchange law, lines 211-214). -/
def odot : ComposablePairs D₀ ⥤ Arrows D₀ where
  obj X := ⟨X.left, X.right, X.fst ⊙ X.snd⟩
  map φ := ⟨φ.left, φ.right, φ.fst ⊙ₘ φ.snd⟩
  map_id X := Arrows.Hom.ext rfl rfl (DoubleCategory.hcompSq_id X.fst X.snd)
  map_comp φ ψ := Arrows.Hom.ext rfl rfl
    (DoubleCategory.hcompSq_vcomp φ.fst φ.snd ψ.fst ψ.snd rfl rfl rfl)

@[simp] theorem odot_obj (X : ComposablePairs D₀) : odot.obj X = Arrows.of (X.fst ⊙ X.snd) := rfl
@[simp] theorem odot_map {X Y : ComposablePairs D₀} (φ : X ⟶ Y) :
    odot.map φ = Arrows.homMk φ.left φ.right (φ.fst ⊙ₘ φ.snd) := rfl

/-- `S(M ⊙ N) = S M` (Shulman line 154, in diagrammatic order), as functors: definitional. -/
theorem odot_S : odot ⋙ Arrows.S = (first ⋙ Arrows.S : ComposablePairs D₀ ⥤ D₀) := rfl

/-- `T(M ⊙ N) = T N` (Shulman line 155, in diagrammatic order), as functors: definitional. -/
theorem odot_T : odot ⋙ Arrows.T = (second ⋙ Arrows.T : ComposablePairs D₀ ⥤ D₀) := rfl

end Category

end ComposablePairs

section Isos

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- A globular isomorphism `M ≅ N` is an isomorphism `(A, B, M) ≅ (A, B, N)` of `D₁` whose
images under `S` and `T` are identities (Shulman lines 162-163, 243-246). -/
def GlobularIso.toArrowsIso {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    Arrows.of M ≅ Arrows.of N where
  hom := Arrows.homMk (𝟙 A) (𝟙 B) e.hom
  inv := Arrows.homMk (𝟙 A) (𝟙 B) e.inv
  hom_inv_id := Arrows.Hom.ext (Category.id_comp _) (Category.id_comp _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans e.hom_inv_id)
  inv_hom_id := Arrows.Hom.ext (Category.id_comp _) (Category.id_comp _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans e.inv_hom_id)

@[simp] theorem GlobularIso.toArrowsIso_hom {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    e.toArrowsIso.hom = Arrows.homMk (𝟙 A) (𝟙 B) e.hom := rfl

@[simp] theorem GlobularIso.toArrowsIso_inv {A B : D₀} {M N : Hor A B} (e : GlobularIso M N) :
    e.toArrowsIso.inv = Arrows.homMk (𝟙 A) (𝟙 B) e.inv := rfl

/-- The associator `a : (M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)` as an isomorphism of `D₁` (Shulman line 159). -/
def associatorIso {A B C D : D₀} (M : Hor A B) (N : Hor B C) (P : Hor C D) :
    Arrows.of ((M ⊙ N) ⊙ P) ≅ Arrows.of (M ⊙ (N ⊙ P)) :=
  (associator M N P).toArrowsIso

/-- The left unitor `l : U_A ⊙ M ≅ M` as an isomorphism of `D₁` (Shulman line 160). -/
def leftUnitorIso {A B : D₀} (M : Hor A B) : Arrows.of (unit A ⊙ M) ≅ Arrows.of M :=
  (leftUnitor M).toArrowsIso

/-- The right unitor `r : M ⊙ U_B ≅ M` as an isomorphism of `D₁` (Shulman line 161). -/
def rightUnitorIso {A B : D₀} (M : Hor A B) : Arrows.of (M ⊙ unit B) ≅ Arrows.of M :=
  (rightUnitor M).toArrowsIso

/-- An equation of squares over a boundary `(f, g)` transported to the boundary
`(𝟙 ≫ f, 𝟙 ≫ g)`, the form the naturality equations take in `D₁`. -/
private theorem vcomp_eq_of_eq {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {f' : A' ⟶ C'} {g' : B' ⟶ D'} {f₁ : A ⟶ C} {g₁ : B ⟶ D} {f₁' : C ⟶ C'} {g₁' : D ⟶ D'}
    {h : A ⟶ C'} {k : B ⟶ D'} {M : Hor A B} {N : Hor A' B'} {N' : Hor C D} {P : Hor C' D'}
    {α : Sq f g M N} {β : Sq f' g' N P} {α' : Sq f₁ g₁ M N'} {β' : Sq f₁' g₁' N' P}
    (w₁ : f ≫ f' = h) (w₂ : g ≫ g' = k) (w₁' : f₁ ≫ f₁' = h) (w₂' : g₁ ≫ g₁' = k)
    (e : vcomp α β w₁ w₂ = vcomp α' β' w₁' w₂')
    {h' : A ⟶ C'} {k' : B ⟶ D'} (u₁ : f ≫ f' = h') (u₂ : g ≫ g' = k') (u₁' : f₁ ≫ f₁' = h')
    (u₂' : g₁ ≫ g₁' = k') : vcomp α β u₁ u₂ = vcomp α' β' u₁' u₂' := by
  subst w₁ w₂ u₁ u₂
  exact e

/-- Naturality of `a` with respect to all squares, in `D₁`: for `α : Sq f g M M'`,
`β : Sq g h N N'`, `γ : Sq h k P P'`, `((α ⊙ₘ β) ⊙ₘ γ) ≫ a_{M', N', P'} = a_{M, N, P} ≫ (α ⊙ₘ (β ⊙ₘ γ))`
as morphisms `of ((M ⊙ N) ⊙ P) ⟶ of (M' ⊙ (N' ⊙ P'))` (the class axiom `associator_naturality`,
whose two sides are over `(f, k)`, moved to the boundary `(f ≫ 𝟙, k ≫ 𝟙) = (𝟙 ≫ f, 𝟙 ≫ k)`). -/
theorem associatorIso_naturality {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'}
    {h : C ⟶ C'} {k : D ⟶ D'} {M : Hor A B} {N : Hor B C} {P : Hor C D} {M' : Hor A' B'}
    {N' : Hor B' C'} {P' : Hor C' D'} (α : Sq f g M M') (β : Sq g h N N') (γ : Sq h k P P') :
    Arrows.homMk f k ((α ⊙ₘ β) ⊙ₘ γ) ≫ (associatorIso M' N' P').hom =
      (associatorIso M N P).hom ≫ Arrows.homMk f k (α ⊙ₘ (β ⊙ₘ γ)) :=
  Arrows.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id k).trans (Category.id_comp k).symm)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (vcomp_eq_of_eq _ _ _ _ (DoubleCategory.associator_naturality α β γ) _ _ _ _))

/-- Naturality of `l` with respect to all squares, in `D₁`: for `α : Sq f g M M'`,
`(U_f ⊙ₘ α) ≫ l_{M'} = l_M ≫ α` as morphisms `of (U_A ⊙ M) ⟶ of M'`. -/
theorem leftUnitorIso_naturality {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B}
    {M' : Hor A' B'} (α : Sq f g M M') :
    Arrows.homMk f g (unitSq f ⊙ₘ α) ≫ (leftUnitorIso M').hom =
      (leftUnitorIso M).hom ≫ Arrows.homMk f g α :=
  Arrows.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (vcomp_eq_of_eq _ _ _ _ (DoubleCategory.leftUnitor_naturality α) _ _ _ _))

/-- Naturality of `r` with respect to all squares, in `D₁`: for `α : Sq f g M M'`,
`(α ⊙ₘ U_g) ≫ r_{M'} = r_M ≫ α` as morphisms `of (M ⊙ U_B) ⟶ of M'`. -/
theorem rightUnitorIso_naturality {A B A' B' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {M : Hor A B}
    {M' : Hor A' B'} (α : Sq f g M M') :
    Arrows.homMk f g (α ⊙ₘ unitSq g) ≫ (rightUnitorIso M').hom =
      (rightUnitorIso M).hom ≫ Arrows.homMk f g α :=
  Arrows.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      (vcomp_eq_of_eq _ _ _ _ (DoubleCategory.rightUnitor_naturality α) _ _ _ _))

end Isos

end DoubleCategory

end Cattrace
