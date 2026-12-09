import Mathlib.CategoryTheory.Bicategory.Basic
import Cattrace.DoubleCategory.Basic

/-!
# The horizontal bicategory of a double category

DAG node `def_horizontal_bicategory`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), lines 243-246
("A 2-morphism where `f` and `g` are identities (such as the constraint isomorphisms `a`, `l`, `r`)
is called *globular*. Every double category `D` has a *horizontal bicategory* `H(D)` consisting of
the objects, 1-cells, and globular 2-morphisms"), and Theorem 4.1, lines 1216-1225 ("If `D` is a
double category, then `H(D)` is a bicategory"; the functor part, `H(F)` for a double functor `F`, is
the node `shulman_symmetric_4_1` and not here). The paper (Campbell–Ponto,
`literature/iterated_traces-src/iterated_traces.tex`) uses `H(D)` as "the underlying bicategory of a
double category" (line 2253, Shulman's Theorem 5.1 quoted as its Theorem).

## What is defined

* `Cattrace.DoubleCategory.horCategory`: for a double category on `D₀` (`Cattrace.DoubleCategory`,
  module `Cattrace.DoubleCategory.Basic`) and objects `A B : D₀`, the category of horizontal 1-cells
  `Hor A B` whose morphisms are the globular squares, with the identity squares and the vertical
  composition `gcomp` of `D₁`. Its axioms are `id_vcomp`, `vcomp_id`, `vcomp_assoc` at identity
  boundaries: the boundary witnesses differ only as proofs of `𝟙 A ≫ 𝟙 A = 𝟙 A`, which are equal by
  proof irrelevance. This is the hom-category of `H(D)`, where the canonical cells `θ` of Shulman's
  Section 3 live; `GlobularIso.toIso` reads a `GlobularIso` of `Basic` off as an isomorphism of it,
  and `GlobularIso.ofIso` goes back.
* `Cattrace.DoubleCategory.Horizontal D₀`: the type of 0-cells of `H(D)`, a one-field wrapper around
  `D₀` (Mathlib's `LocallyDiscrete` pattern). A wrapper is needed because `Bicategory` is a class on
  the type of 0-cells and `D₀` already carries the category of vertical 1-morphisms: on a synonym by
  `def`, `𝟙 A` would be ambiguous between the vertical identity and the unit 1-cell `U_A`.
* `Cattrace.DoubleCategory.Horizontal.bicategory`: the instance `Bicategory.{w, v'} (Horizontal D₀)`,
  the node's `H(D)`: 1-cells `a ⟶ b := Hor a.as b.as`, `𝟙 a := U_a`, `M ≫ N := M ⊙ N`
  (diagrammatic, as in `Basic`), hom-categories `horCategory`, whiskerings `M ◁ η := 1_M ⊙ₘ η` and
  `η ▷ N := η ⊙ₘ 1_N`, associator and unitors the globular isomorphisms `a`, `l`, `r` of `D`.

## Convention: the 2-cells of `H(D)`

A 2-cell `η : M ⟶ N` of `H(D)` between 1-cells `M N : a ⟶ b`, that is `M N : Hor A B` with `A = a.as`,
`B = b.as`, **is** a globular square `η : Sq (𝟙 A) (𝟙 B) M N` of `D` (`hom_def`, by `rfl`), the identity
2-cell `𝟙 M` is the identity square `idSq M` (`id_def`) and the vertical composition `η ≫ θ` of
2-cells is `gcomp η θ`, the vertical composition of `D₁` over identity boundaries (`comp_def`). So a
square of `D` over `(𝟙 A, 𝟙 B)` can be used as a 2-cell of `H(D)` as it is, and conversely; a
`GlobularIso` is an `Iso` of the hom-category through `GlobularIso.toIso`.

## The axioms (Shulman's Theorem 4.1; the node lists them one by one)

Each field of Mathlib's `Bicategory` is one axiom of `Cattrace.DoubleCategory` restricted to globular
squares: `whiskerLeft_id`, `id_whiskerRight` are `hcompSq_id` (`⊙` preserves identities);
`whiskerLeft_comp`, `comp_whiskerRight` and `whisker_exchange` are the interchange law `hcompSq_vcomp`
with the unit laws of vertical composition (the lemmas `idSq_hcompSq_gcomp`, `gcomp_hcompSq_idSq`,
`hcompSq_eq_gcomp_idSq_hcompSq`, `hcompSq_eq_gcomp_hcompSq_idSq` below); `id_whiskerLeft`,
`whiskerRight_id` are the naturality of `l`, `r` at a globular square, with `U_{𝟙 A} = 1_{U_A}`
(`unitSq_id`); `comp_whiskerLeft`, `whiskerRight_comp`, `whisker_assoc` are the naturality of `a` at
two identity squares and one globular square, with `hcompSq_id`; `pentagon` and `triangle` are those
of `D` verbatim (`Basic` states them in Mathlib's form). Every axiom is proved; nothing is left open.

## Conventions and universes

Those of `Cattrace.DoubleCategory.Basic`: `M ⊙ N : A ⇸ C` for `M : A ⇸ B`, `N : B ⇸ C` (Shulman's
`N ⊙ M`), so `M ≫ N` in `H(D)` is `M ⊙ N`, as the paper reads `⊙` (node `mathlib_bicategory`).
Objects `Type u`, vertical 1-morphisms `Type v`, horizontal 1-cells `Type v'`, squares `Type w`;
`H(D)` is a `Bicategory.{w, v'}` on a `Type u`. The unfolding lemmas (`hom_def`, `id_def`, `comp_def`,
`Horizontal.whiskerLeft_def`, ...) are `rfl` and deliberately not `simp` lemmas, so that `simp` keeps
working in the bicategorical language of `H(D)`; `Horizontal.hcompSq_eq_whiskerRight_comp_whiskerLeft`
and its twin write the horizontal composite of two globular squares as whiskerings.

For `D = Mod(C)` (node `def_mod_double_category`) the node says `H(D)` is Mathlib's
`Bimod.monBicategory` by construction; nothing of that is here. A hand writing that instance should
note that if `Hor A B` is *literally* `Bimod A B`, typeclass resolution (which unfolds class
projections of a concrete instance) can turn a goal `Category (Hor A B)` into `Category (Bimod A B)`
and find Mathlib's instance, whose morphisms are `Bimod.Hom` and not the globular squares.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

/-! ### The 0-cells -/

/-- The 0-cells of the horizontal bicategory `H(D)` of a double category on `D₀` (Shulman, lines
243-246): the objects of `D`, wrapped so that `H(D)` can be a `Bicategory` instance beside the
category of vertical 1-morphisms on `D₀`. `⟨A⟩ : Horizontal D₀` is the object `A` as a 0-cell of
`H(D)`, and `a.as` is the object of `D₀` under the 0-cell `a`. -/
@[ext]
structure Horizontal (D₀ : Type u) where
  /-- The object of `D` under a 0-cell of `H(D)`. -/
  as : D₀

@[simp]
theorem Horizontal.mk_as {D₀ : Type u} (a : Horizontal D₀) : Horizontal.mk a.as = a :=
  rfl

section CategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategoryStruct.{w, v'} D₀]

/-- The 1-cells and their composition in `H(D)`: `a ⟶ b` is `Hor a.as b.as`, the identity 1-cell of
`a` is the horizontal unit `U_a`, and `M ≫ N` is `M ⊙ N` (diagrammatic). -/
instance Horizontal.categoryStruct : CategoryStruct.{v'} (Horizontal D₀) where
  Hom a b := Hor a.as b.as
  id a := unit a.as
  comp M N := M ⊙ N

/-- A 1-cell `a ⟶ b` of `H(D)` is a horizontal 1-cell `a.as ⇸ b.as` of `D`. -/
theorem Horizontal.hom_def (a b : Horizontal D₀) : (a ⟶ b) = Hor a.as b.as :=
  rfl

/-- The identity 1-cell of `H(D)` is the horizontal unit. -/
theorem Horizontal.id_def (a : Horizontal D₀) : 𝟙 a = unit a.as :=
  rfl

/-- Composition of 1-cells in `H(D)` is horizontal composition. -/
theorem Horizontal.comp_def {a b c : Horizontal D₀} (M : a ⟶ b) (N : b ⟶ c) : M ≫ N = M ⊙ N :=
  rfl

end CategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-! ### The category of globular squares -/

/-- The hom-category of the horizontal bicategory `H(D)` (Shulman, lines 243-246): the horizontal
1-cells `M N : A ⇸ B` with the globular squares `Sq (𝟙 A) (𝟙 B) M N` as morphisms, the identity
squares as identities and the vertical composition of `D₁` (`gcomp`) as composition. The axioms are
`id_vcomp`, `vcomp_id` and `vcomp_assoc` of `D` over identity boundaries (the boundary witnesses are
proofs of `𝟙 A ≫ 𝟙 A = 𝟙 A` and agree by proof irrelevance). -/
instance horCategory (A B : D₀) : Category.{w} (Hor A B) where
  Hom M N := Sq (𝟙 A) (𝟙 B) M N
  id M := idSq M
  comp α β := gcomp α β
  id_comp α := id_vcomp α
  comp_id α := vcomp_id α
  assoc α β γ :=
    vcomp_assoc α β γ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _)

section HomCategory

variable {A B : D₀}

/-- A morphism `M ⟶ N` of `Hor A B`, a 2-cell of `H(D)`, is a globular square. -/
theorem hom_def (M N : Hor A B) : (M ⟶ N) = Sq (𝟙 A) (𝟙 B) M N :=
  rfl

/-- The identity of `M` in `Hor A B` is the identity square `1_M`. -/
theorem id_def (M : Hor A B) : 𝟙 M = idSq M :=
  rfl

/-- Composition in `Hor A B` is the vertical composition of globular squares. -/
theorem comp_def {M N P : Hor A B} (α : M ⟶ N) (β : N ⟶ P) : α ≫ β = gcomp α β :=
  rfl

/-- A globular isomorphism (`Cattrace.DoubleCategory.GlobularIso`) read as an isomorphism of the
category of globular squares: the four fields are the four fields. The unfolding lemmas
`toIso_hom`, `toIso_inv` are `rfl` and not `simp` lemmas, so that `simp` treats `e.toIso` as an
isomorphism (`Iso.hom_inv_id` and its kin apply) rather than taking it apart into squares. -/
def GlobularIso.toIso {M N : Hor A B} (e : GlobularIso M N) : M ≅ N where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

theorem GlobularIso.toIso_hom {M N : Hor A B} (e : GlobularIso M N) : e.toIso.hom = e.hom :=
  rfl

theorem GlobularIso.toIso_inv {M N : Hor A B} (e : GlobularIso M N) : e.toIso.inv = e.inv :=
  rfl

/-- An isomorphism of the category of globular squares as a globular isomorphism. -/
def GlobularIso.ofIso {M N : Hor A B} (e : M ≅ N) : GlobularIso M N where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

theorem GlobularIso.ofIso_hom {M N : Hor A B} (e : M ≅ N) : (ofIso e).hom = e.hom :=
  rfl

theorem GlobularIso.ofIso_inv {M N : Hor A B} (e : M ≅ N) : (ofIso e).inv = e.inv :=
  rfl

@[simp]
theorem GlobularIso.ofIso_toIso {M N : Hor A B} (e : GlobularIso M N) : ofIso e.toIso = e :=
  rfl

@[simp]
theorem GlobularIso.toIso_ofIso {M N : Hor A B} (e : M ≅ N) : (ofIso e).toIso = e :=
  rfl

end HomCategory

/-! ### Interchange on globular squares

The interchange law `hcompSq_vcomp` with one factor an identity square, in the four forms the
bicategory axioms `whiskerLeft_comp`, `comp_whiskerRight` and `whisker_exchange` take; written with
`gcomp`, so that they are statements about squares. -/

section Interchange

variable {A B C : D₀}

/-- `1_M ⊙ (η then θ) = (1_M ⊙ η) then (1_M ⊙ θ)`: interchange with `1_M = 1_M then 1_M`. -/
theorem idSq_hcompSq_gcomp (M : Hor A B) {N N' N'' : Hor B C} (η : Sq (𝟙 B) (𝟙 C) N N')
    (θ : Sq (𝟙 B) (𝟙 C) N' N'') :
    idSq M ⊙ₘ gcomp η θ = gcomp (idSq M ⊙ₘ η) (idSq M ⊙ₘ θ) := by
  have h := hcompSq_vcomp (idSq M) η (idSq M) θ (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
    (Category.id_comp (𝟙 C))
  rw [vcomp_id] at h
  exact h

/-- `(η then θ) ⊙ 1_N = (η ⊙ 1_N) then (θ ⊙ 1_N)`: interchange with `1_N = 1_N then 1_N`. -/
theorem gcomp_hcompSq_idSq {M M' M'' : Hor A B} (η : Sq (𝟙 A) (𝟙 B) M M')
    (θ : Sq (𝟙 A) (𝟙 B) M' M'') (N : Hor B C) :
    gcomp η θ ⊙ₘ idSq N = gcomp (η ⊙ₘ idSq N) (θ ⊙ₘ idSq N) := by
  have h := hcompSq_vcomp η (idSq N) θ (idSq N) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
    (Category.id_comp (𝟙 C))
  rw [vcomp_id] at h
  exact h

/-- The horizontal composite of two globular squares is "first `θ`, then `η`":
`η ⊙ θ = (1_M ⊙ θ) then (η ⊙ 1_{N'})`, by interchange and the unit laws. -/
theorem hcompSq_eq_gcomp_idSq_hcompSq {M M' : Hor A B} {N N' : Hor B C} (η : Sq (𝟙 A) (𝟙 B) M M')
    (θ : Sq (𝟙 B) (𝟙 C) N N') :
    η ⊙ₘ θ = gcomp (idSq M ⊙ₘ θ) (η ⊙ₘ idSq N') := by
  have h := hcompSq_vcomp (idSq M) θ η (idSq N') (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
    (Category.id_comp (𝟙 C))
  rw [id_vcomp, vcomp_id] at h
  exact h

/-- The horizontal composite of two globular squares is "first `η`, then `θ`":
`η ⊙ θ = (η ⊙ 1_N) then (1_{M'} ⊙ θ)`, by interchange and the unit laws. -/
theorem hcompSq_eq_gcomp_hcompSq_idSq {M M' : Hor A B} {N N' : Hor B C} (η : Sq (𝟙 A) (𝟙 B) M M')
    (θ : Sq (𝟙 B) (𝟙 C) N N') :
    η ⊙ₘ θ = gcomp (η ⊙ₘ idSq N) (idSq M' ⊙ₘ θ) := by
  have h := hcompSq_vcomp η (idSq N) (idSq M') θ (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
    (Category.id_comp (𝟙 C))
  rw [vcomp_id, id_vcomp] at h
  exact h

end Interchange

/-! ### The horizontal bicategory -/

namespace Horizontal

/-- The hom-categories of `H(D)`: for 0-cells `a b`, the 1-cells `a ⟶ b = Hor a.as b.as` form the
category `horCategory a.as b.as` of globular squares. (Stated on `a ⟶ b` as well as on `Hor A B`, so
that instance resolution finds it in either spelling; the two are the same instance by unfolding.) -/
instance globularCategory (a b : Horizontal D₀) : Category.{w} (a ⟶ b) :=
  horCategory a.as b.as

/-- The horizontal bicategory `H(D)` of a double category `D` on `D₀` (the node
`def_horizontal_bicategory`; Shulman, lines 243-246 and Theorem 4.1, lines 1216-1225): 0-cells the
objects of `D`, 1-cells the horizontal 1-cells, 2-cells the globular squares with the vertical
composition of `D₁` (`horCategory`), `𝟙 a = U_a`, `M ≫ N = M ⊙ N`, whiskerings `M ◁ η = 1_M ⊙ₘ η`
and `η ▷ N = η ⊙ₘ 1_N`, associator and unitors the globular isomorphisms `a`, `l`, `r` of `D`. The
axioms are those of `D` on globular squares: functoriality of `⊙` on squares (`hcompSq_id`,
`hcompSq_vcomp`, through the lemmas of the section "Interchange on globular squares"), naturality
of `a`, `l`, `r` in globular squares (with `unitSq_id` and `hcompSq_id` to reduce the identity
squares), and the pentagon and triangle of `D`. -/
instance bicategory : Bicategory.{w, v'} (Horizontal D₀) where
  homCategory a b := globularCategory a b
  whiskerLeft M _ _ η := idSq M ⊙ₘ η
  whiskerRight η N := η ⊙ₘ idSq N
  associator M N P := (DoubleCategory.associator M N P).toIso
  leftUnitor M := (DoubleCategory.leftUnitor M).toIso
  rightUnitor M := (DoubleCategory.rightUnitor M).toIso
  whiskerLeft_id M N := hcompSq_id M N
  whiskerLeft_comp M _ _ _ η θ := idSq_hcompSq_gcomp M η θ
  id_whiskerLeft η := by
    rw [← Category.assoc]
    refine (Iso.eq_comp_inv (DoubleCategory.leftUnitor _).toIso).2 ?_
    have h := leftUnitor_naturality (D₀ := D₀) η
    rw [unitSq_id] at h
    exact h
  comp_whiskerLeft M N _ _ η := by
    rw [← Category.assoc]
    refine (Iso.eq_comp_inv (DoubleCategory.associator M N _).toIso).2 ?_
    have h := associator_naturality (idSq M) (idSq N) η
    rw [hcompSq_id] at h
    exact h
  id_whiskerRight M N := hcompSq_id M N
  comp_whiskerRight η θ N := gcomp_hcompSq_idSq η θ N
  whiskerRight_id η := by
    rw [← Category.assoc]
    refine (Iso.eq_comp_inv (DoubleCategory.rightUnitor _).toIso).2 ?_
    have h := rightUnitor_naturality (D₀ := D₀) η
    rw [unitSq_id] at h
    exact h
  whiskerRight_comp η N P := by
    refine (Iso.eq_inv_comp (DoubleCategory.associator _ N P).toIso).2 ?_
    have h := associator_naturality η (idSq N) (idSq P)
    rw [hcompSq_id] at h
    exact h.symm
  whisker_assoc M _ _ η P := by
    rw [← Category.assoc]
    refine (Iso.eq_comp_inv (DoubleCategory.associator M _ P).toIso).2 ?_
    exact associator_naturality (idSq M) η (idSq P)
  whisker_exchange η θ :=
    (hcompSq_eq_gcomp_idSq_hcompSq η θ).symm.trans (hcompSq_eq_gcomp_hcompSq_idSq η θ)
  pentagon M N P Q := DoubleCategory.pentagon M N P Q
  triangle M N := DoubleCategory.triangle M N

/-! The structure of `H(D)` read back in `D`: `rfl` lemmas, not `simp` lemmas (see the module
docstring). -/

variable {a b c d : Horizontal D₀}

/-- Left whiskering in `H(D)` is horizontal composition with an identity square on the left. -/
theorem whiskerLeft_def (M : a ⟶ b) {N N' : b ⟶ c} (η : N ⟶ N') :
    Bicategory.whiskerLeft M η = idSq M ⊙ₘ η :=
  rfl

/-- Right whiskering in `H(D)` is horizontal composition with an identity square on the right. -/
theorem whiskerRight_def {M M' : a ⟶ b} (η : M ⟶ M') (N : b ⟶ c) :
    Bicategory.whiskerRight η N = η ⊙ₘ idSq N :=
  rfl

/-- The associator of `H(D)` is the globular isomorphism `a` of `D`. -/
theorem associator_def (M : a ⟶ b) (N : b ⟶ c) (P : c ⟶ d) :
    Bicategory.associator M N P = (DoubleCategory.associator M N P).toIso :=
  rfl

/-- The left unitor of `H(D)` is the globular isomorphism `l` of `D`. -/
theorem leftUnitor_def (M : a ⟶ b) :
    Bicategory.leftUnitor M = (DoubleCategory.leftUnitor M).toIso :=
  rfl

/-- The right unitor of `H(D)` is the globular isomorphism `r` of `D`. -/
theorem rightUnitor_def (M : a ⟶ b) :
    Bicategory.rightUnitor M = (DoubleCategory.rightUnitor M).toIso :=
  rfl

/-- The horizontal composite of two globular squares, as 2-cells of `H(D)`:
`η ⊙ₘ θ = (η ▷ N) ≫ (M' ◁ θ)`. -/
theorem hcompSq_eq_whiskerRight_comp_whiskerLeft {M M' : a ⟶ b} {N N' : b ⟶ c} (η : M ⟶ M')
    (θ : N ⟶ N') :
    η ⊙ₘ θ = Bicategory.whiskerRight η N ≫ Bicategory.whiskerLeft M' θ :=
  hcompSq_eq_gcomp_hcompSq_idSq η θ

/-- The horizontal composite of two globular squares, as 2-cells of `H(D)`:
`η ⊙ₘ θ = (M ◁ θ) ≫ (η ▷ N')`. -/
theorem hcompSq_eq_whiskerLeft_comp_whiskerRight {M M' : a ⟶ b} {N N' : b ⟶ c} (η : M ⟶ M')
    (θ : N ⟶ N') :
    η ⊙ₘ θ = Bicategory.whiskerLeft M θ ≫ Bicategory.whiskerRight η N' :=
  hcompSq_eq_gcomp_idSq_hcompSq η θ

end Horizontal

end Cattrace.DoubleCategory
