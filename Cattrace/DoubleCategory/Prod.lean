import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Bicategory.Product
import Cattrace.DoubleCategory.Basic
import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Horizontal

/-!
# The product of two double categories

DAG node `def_double_category_prod`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`) uses the product
`D × E` of double categories without comment, as the product in the strict 2-category `Dbl` of double
categories (line 346): the tensor product of a monoidal double category is a functor `⊗ : D × D → D`
(Definition 2.9, line 357), "the functor `H` evidently preserves products" (line 1680), and "a companion
in `D × D` is simply a pair of companions in `D`" (proof of Lemma 3.17, line 991).

`D × E` has as objects the pairs `(A, A')`, as vertical 1-morphisms the pairs `(f, f')`, as horizontal
1-cells `(M, M') : (A, A') ⇸ (B, B')` the pairs, as squares the pairs of squares, and every operation
and constraint componentwise. In the indexed presentation of `Cattrace.DoubleCategory.Basic` this is:

* `Cattrace.DoubleCategory.prodStruct`, `Cattrace.DoubleCategory.prod`: the instances
  `DoubleCategoryStruct (D₀ × E₀)` and `DoubleCategory (D₀ × E₀)` on Mathlib's product category
  `CategoryTheory.prod` (whose morphisms `(A, A') ⟶ (B, B')` are literally the pairs
  `(A ⟶ B) × (A' ⟶ B')`, with `𝟙 (A, A') = (𝟙 A, 𝟙 A')` and `(f, f') ≫ (g, g') = (f ≫ g, f' ≫ g')`
  by definition): `Hor (A, A') (B, B') := Hor A B × Hor A' B'`,
  `Sq (f, f') (g, g') (M, M') (N, N') := Sq f g M N × Sq f' g' M' N'`, identity squares, vertical and
  horizontal composition, units and unit squares componentwise; the constraints `a`, `l`, `r` are the
  pairs `GlobularIso.prod` of those of `D` and `E`; every axiom is the pair of the axioms of `D` and `E`
  (`Prod.ext`), the boundary witnesses of `vcomp` agreeing by proof irrelevance.
* `Cattrace.DoubleFunctor.fst`, `Cattrace.DoubleFunctor.snd`: the projections `π₁ : D × E → D`,
  `π₂ : D × E → E` as double functors (`def_double_functor`), over Mathlib's `CategoryTheory.Prod.fst`,
  `Prod.snd`, with identity constraints; `π₁ α = α.1` on the nose (`fst_mapSq`).
* `Cattrace.DoubleFunctor.pair F G`: the pairing `(F, G) : K → D × E` of double functors `F : K → D`,
  `G : K → E`, over Mathlib's `Functor.prod'`, componentwise on everything, with constraints
  `((F, G))_U = (F_U, G_U)` and `((F, G))_⊙ = (F_⊙, G_⊙)`. The projections and the pairing are what
  makes `D × E` the product in `Dbl` (the node: "the projections are double functors and a double
  functor into `D × E` is a pair of double functors"); the equations `π₁ ∘ (F, G) = F`, `π₂ ∘ (F, G) = G`
  and the derived constructions `F × F'`, the twist `τ` are the nodes `def_double_functor_constructions`
  and `lem_double_functor_constructions_axioms`, not here.
* (P1) `H(D × E) = H(D) × H(E)` as bicategories: `Cattrace.DoubleCategory.Horizontal.toProd` and
  `Cattrace.DoubleCategory.Horizontal.ofProd`, strict pseudofunctors (Mathlib's `StrictPseudofunctor`,
  identity constraints) between the horizontal bicategory `H(D × E)` of the product
  (`Cattrace.DoubleCategory.Horizontal (D₀ × E₀)`, node `def_horizontal_bicategory`) and Mathlib's
  product bicategory `H(D) × H(E)` (`CategoryTheory.Bicategory.prod`, node `mathlib_product_bicategory`),
  mutually inverse on 0-cells, 1-cells and 2-cells by `rfl` (`toProd_ofProd_obj`, ..., and the
  0-cell equivalence `prodEquiv`): "`H` evidently preserves products". The 1-cells, 2-cells,
  compositions, whiskerings, associator and unitors of `H(D × E)` are those of `H(D) × H(E)` by
  definition, which is what makes both pseudofunctors strict, every axiom holding componentwise
  (`Prod.ext`, then a shape `x = 𝟙 ≫ (x ≫ 𝟙)` and its kin in `H(D)`, `H(E)`); for the
  `n`-fold product `D × (D × D)` the identification is iterated with the product of pseudofunctors
  (`CategoryTheory.Pseudofunctor.prod`, node `def_pseudofunctor_prod`), the bracketing
  `D × (D × D)` being the one Lean writes for `D × D × D`.

Not here, as the node prescribes: (P2) a companion of `(f, f')` is a pair of companions, so `D × E`
is fibrant when `D` and `E` are (node `lem_double_category_prod_companion`, Shulman line 991), and
(P3) `θ_{(f̂, ĝ), (f̂', ĝ')} = (θ_{f̂, f̂'}, θ_{ĝ, ĝ'})` (node `lem_double_category_prod_theta`); the
shape of the definition lets them be stated as `Companion (f, f')` with hat `(f̂, f̂')` and squares the
pairs, and as an equation of `GlobularIso.prod`s, whose components `GlobularIso.fst`, `GlobularIso.snd`
are the component isomorphisms. The terminal double category and the unit functor `I : 1 → D` are not
defined: the unit of a monoidal double category is treated as an object (the node; the constant
functor `Cattrace.DoubleFunctor.const`).

## Conventions

Those of `Cattrace.DoubleCategory.Basic`: composition is diagrammatic, `M ⊙ N : A ⇸ C` for `M : A ⇸ B`,
`N : B ⇸ C` (Shulman's `N ⊙ M`), `α ⊙ₘ β` the horizontal composite of squares, `vcomp α β _ _` the
vertical one ("`α` then `β`"); on the product every one of them is the pair of the componentwise
operations, by `rfl`. Universes: the product of a double category with objects in `Type u₁`,
vertical 1-morphisms in `Type v₁`, horizontal 1-cells in `Type v₁'`, squares in `Type w₁` with one in
`u₂, v₂, v₂', w₂` lives in `max u₁ u₂`, `max v₁ v₂`, `max v₁' v₂'`, `max w₁ w₂`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃

open CategoryTheory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

/-! ### The data of the product -/

section Struct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategoryStruct.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategoryStruct.{w₂, v₂'} E₀]

/-- The data of the product double category `D × E` on Mathlib's product category `D₀ × E₀` (the
node `def_double_category_prod`; Shulman lines 357, 991, 1680): horizontal 1-cells
`(A, A') ⇸ (B, B')` the pairs `(M, M')` of a 1-cell `M : A ⇸ B` of `D` and a 1-cell `M' : A' ⇸ B'` of
`E`, squares over `((f, f'), (g, g'))` the pairs of a square of `D` over `(f, g)` and a square of `E`
over `(f', g')`, identity squares, vertical composition (with the boundary witnesses projected),
horizontal units, unit squares and horizontal composition of 1-cells and squares componentwise. -/
instance DoubleCategory.prodStruct :
    DoubleCategoryStruct.{max w₁ w₂, max v₁' v₂'} (D₀ × E₀) where
  Hor A B := Hor A.1 B.1 × Hor A.2 B.2
  Sq f g M N := Sq f.1 g.1 M.1 N.1 × Sq f.2 g.2 M.2 N.2
  idSq M := (idSq M.1, idSq M.2)
  vcomp α β hf hg :=
    (vcomp α.1 β.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg),
      vcomp α.2 β.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg))
  unit A := (unit A.1, unit A.2)
  unitSq f := (unitSq f.1, unitSq f.2)
  hcomp M N := (M.1 ⊙ N.1, M.2 ⊙ N.2)
  hcompSq α β := (α.1 ⊙ₘ β.1, α.2 ⊙ₘ β.2)

namespace DoubleCategory

variable {P Q : D₀ × E₀}

/-- The pair `(e, e') : (M, M') ≅ (N, N')` of two globular isomorphisms `e : M ≅ N` of `D` and
`e' : M' ≅ N'` of `E`, a globular isomorphism of the product `D × E` between the 1-cells
`(M, M'), (N, N') : P ⇸ Q` (for `P = (A, A')`, `Q = (B, B')`): its squares are the pairs of squares.
The constraints `a`, `l`, `r` of `D × E` are such pairs, and so are the constraints `(F_U, G_U)`,
`(F_⊙, G_⊙)` of a pairing `(F, G)`. -/
def GlobularIso.prod {M N : Hor P.1 Q.1} {M' N' : Hor P.2 Q.2} (e : GlobularIso M N)
    (e' : GlobularIso M' N') :
    GlobularIso (D₀ := D₀ × E₀) (A := P) (B := Q) (M, M') (N, N') where
  hom := (e.hom, e'.hom)
  inv := (e.inv, e'.inv)
  hom_inv_id := Prod.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id e'.inv_hom_id

@[simp] theorem GlobularIso.prod_hom {M N : Hor P.1 Q.1} {M' N' : Hor P.2 Q.2} (e : GlobularIso M N)
    (e' : GlobularIso M' N') : (e.prod e').hom = (e.hom, e'.hom) := rfl

@[simp] theorem GlobularIso.prod_inv {M N : Hor P.1 Q.1} {M' N' : Hor P.2 Q.2} (e : GlobularIso M N)
    (e' : GlobularIso M' N') : (e.prod e').inv = (e.inv, e'.inv) := rfl

/-- The first component `e.1 : M.1 ≅ N.1` of a globular isomorphism `e : M ≅ N` of the product
`D × E`, a globular isomorphism of `D`. -/
def GlobularIso.fst {M N : Hor P Q} (e : GlobularIso M N) : GlobularIso M.1 N.1 where
  hom := e.hom.1
  inv := e.inv.1
  hom_inv_id := congrArg Prod.fst e.hom_inv_id
  inv_hom_id := congrArg Prod.fst e.inv_hom_id

/-- The second component `e.2 : M.2 ≅ N.2` of a globular isomorphism `e : M ≅ N` of the product
`D × E`, a globular isomorphism of `E`. -/
def GlobularIso.snd {M N : Hor P Q} (e : GlobularIso M N) : GlobularIso M.2 N.2 where
  hom := e.hom.2
  inv := e.inv.2
  hom_inv_id := congrArg Prod.snd e.hom_inv_id
  inv_hom_id := congrArg Prod.snd e.inv_hom_id

@[simp] theorem GlobularIso.fst_hom {M N : Hor P Q} (e : GlobularIso M N) :
    e.fst.hom = e.hom.1 := rfl

@[simp] theorem GlobularIso.snd_hom {M N : Hor P Q} (e : GlobularIso M N) :
    e.snd.hom = e.hom.2 := rfl

@[simp] theorem GlobularIso.fst_prod {M N : Hor P.1 Q.1} {M' N' : Hor P.2 Q.2} (e : GlobularIso M N)
    (e' : GlobularIso M' N') : (e.prod e').fst = e := rfl

@[simp] theorem GlobularIso.snd_prod {M N : Hor P.1 Q.1} {M' N' : Hor P.2 Q.2} (e : GlobularIso M N)
    (e' : GlobularIso M' N') : (e.prod e').snd = e' := rfl

/-- A globular isomorphism of the product is the pair of its components. -/
theorem GlobularIso.prod_fst_snd {M N : Hor P Q} (e : GlobularIso M N) :
    e.fst.prod e.snd = e := rfl

end DoubleCategory

end Struct

/-! ### The axioms -/

section Axioms

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- The product double category `D × E` (the node `def_double_category_prod`; Shulman lines 357, 991,
1680: the product in `Dbl`), on Mathlib's product category `D₀ × E₀`, with the data of
`Cattrace.DoubleCategory.prodStruct`: the associator and the unitors are the pairs
`GlobularIso.prod` of those of `D` and `E`, and every axiom holds componentwise, as the pair
(`Prod.ext`) of the corresponding axioms of `D` and `E`; the boundary witnesses of the vertical
composites (`congrArg Prod.fst h` against `Category.comp_id f.1` and the like) are proofs of one
proposition and agree by proof irrelevance. -/
instance DoubleCategory.prod : DoubleCategory.{max w₁ w₂, max v₁' v₂'} (D₀ × E₀) where
  vcomp_id α := Prod.ext (DoubleCategory.vcomp_id α.1) (DoubleCategory.vcomp_id α.2)
  id_vcomp α := Prod.ext (DoubleCategory.id_vcomp α.1) (DoubleCategory.id_vcomp α.2)
  vcomp_assoc α β γ _ _ _ _ _ _ h₁₂ k₁₂ h₂₃ k₂₃ h k h' k' :=
    Prod.ext
      (DoubleCategory.vcomp_assoc α.1 β.1 γ.1 (congrArg Prod.fst h₁₂) (congrArg Prod.fst k₁₂)
        (congrArg Prod.fst h₂₃) (congrArg Prod.fst k₂₃) (congrArg Prod.fst h) (congrArg Prod.fst k)
        (congrArg Prod.fst h') (congrArg Prod.fst k'))
      (DoubleCategory.vcomp_assoc α.2 β.2 γ.2 (congrArg Prod.snd h₁₂) (congrArg Prod.snd k₁₂)
        (congrArg Prod.snd h₂₃) (congrArg Prod.snd k₂₃) (congrArg Prod.snd h) (congrArg Prod.snd k)
        (congrArg Prod.snd h') (congrArg Prod.snd k'))
  unitSq_id A := Prod.ext (DoubleCategory.unitSq_id A.1) (DoubleCategory.unitSq_id A.2)
  unitSq_comp hfg :=
    Prod.ext (DoubleCategory.unitSq_comp (congrArg Prod.fst hfg))
      (DoubleCategory.unitSq_comp (congrArg Prod.snd hfg))
  hcompSq_id M N := Prod.ext (DoubleCategory.hcompSq_id M.1 N.1) (DoubleCategory.hcompSq_id M.2 N.2)
  hcompSq_vcomp α β α' β' hf hg hh :=
    Prod.ext
      (DoubleCategory.hcompSq_vcomp α.1 β.1 α'.1 β'.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg)
        (congrArg Prod.fst hh))
      (DoubleCategory.hcompSq_vcomp α.2 β.2 α'.2 β'.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg)
        (congrArg Prod.snd hh))
  associator M N P :=
    GlobularIso.prod (DoubleCategory.associator M.1 N.1 P.1) (DoubleCategory.associator M.2 N.2 P.2)
  leftUnitor M := GlobularIso.prod (DoubleCategory.leftUnitor M.1) (DoubleCategory.leftUnitor M.2)
  rightUnitor M := GlobularIso.prod (DoubleCategory.rightUnitor M.1) (DoubleCategory.rightUnitor M.2)
  associator_naturality α β γ :=
    Prod.ext (DoubleCategory.associator_naturality α.1 β.1 γ.1)
      (DoubleCategory.associator_naturality α.2 β.2 γ.2)
  leftUnitor_naturality α :=
    Prod.ext (DoubleCategory.leftUnitor_naturality α.1) (DoubleCategory.leftUnitor_naturality α.2)
  rightUnitor_naturality α :=
    Prod.ext (DoubleCategory.rightUnitor_naturality α.1) (DoubleCategory.rightUnitor_naturality α.2)
  pentagon M N P Q :=
    Prod.ext (DoubleCategory.pentagon M.1 N.1 P.1 Q.1) (DoubleCategory.pentagon M.2 N.2 P.2 Q.2)
  triangle M N := Prod.ext (DoubleCategory.triangle M.1 N.1) (DoubleCategory.triangle M.2 N.2)

namespace DoubleCategory

/-! The structure of `D × E` read off componentwise: `rfl` lemmas. -/

variable {A B C : D₀ × E₀}

theorem prod_hcomp_fst (M : Hor A B) (N : Hor B C) : (M ⊙ N).1 = M.1 ⊙ N.1 := rfl
theorem prod_hcomp_snd (M : Hor A B) (N : Hor B C) : (M ⊙ N).2 = M.2 ⊙ N.2 := rfl
theorem prod_unit_fst (A : D₀ × E₀) : (unit A).1 = unit A.1 := rfl
theorem prod_unit_snd (A : D₀ × E₀) : (unit A).2 = unit A.2 := rfl
theorem prod_idSq_fst (M : Hor A B) : (idSq M).1 = idSq M.1 := rfl
theorem prod_idSq_snd (M : Hor A B) : (idSq M).2 = idSq M.2 := rfl
theorem prod_associator (M : Hor A B) (N : Hor B C) {D : D₀ × E₀} (P : Hor C D) :
    DoubleCategory.associator M N P =
      GlobularIso.prod (DoubleCategory.associator M.1 N.1 P.1)
        (DoubleCategory.associator M.2 N.2 P.2) := rfl
theorem prod_leftUnitor (M : Hor A B) :
    DoubleCategory.leftUnitor M =
      GlobularIso.prod (DoubleCategory.leftUnitor M.1) (DoubleCategory.leftUnitor M.2) := rfl
theorem prod_rightUnitor (M : Hor A B) :
    DoubleCategory.rightUnitor M =
      GlobularIso.prod (DoubleCategory.rightUnitor M.1) (DoubleCategory.rightUnitor M.2) := rfl

end DoubleCategory

end Axioms

/-! ### The projections and the pairing -/

namespace DoubleFunctor

section Projections

variable (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  (E₀ : Type u₂) [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- The first projection `π₁ : D × E → D`, a double functor (the node: "the projections are double
functors"): Mathlib's `CategoryTheory.Prod.fst` on objects and vertical 1-morphisms, the first
component on horizontal 1-cells and on squares (`π₁ α = α.1` on the nose, `fst_mapSq`), with identity
constraints `(π₁)_U = 1`, `(π₁)_⊙ = 1`, since the units and composites of `D × E` are the pairs. -/
def fst : DoubleFunctor (D₀ × E₀) D₀ where
  toFunctor := CategoryTheory.Prod.fst D₀ E₀
  mapHor M := M.1
  mapSq α _ _ hf hg := by subst hf hg; exact α.1
  mapSq_id _ := rfl
  mapSq_vcomp _ _ _ _ _ _ h k := by subst h k; rfl
  mapUnit _ := GlobularIso.refl _
  mapHcomp _ _ := GlobularIso.refl _
  mapUnit_naturality f := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
    rfl
  mapHcomp_naturality α β := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
    rfl
  map_associator M N P := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.gcomp_id,
      DoubleCategory.id_gcomp]
    rfl
  map_leftUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]
    rfl
  map_rightUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]
    rfl

/-- The second projection `π₂ : D × E → E`, a double functor: Mathlib's `CategoryTheory.Prod.snd` on
objects and vertical 1-morphisms, the second component on horizontal 1-cells and squares
(`π₂ α = α.2` on the nose, `snd_mapSq`), with identity constraints. -/
def snd : DoubleFunctor (D₀ × E₀) E₀ where
  toFunctor := CategoryTheory.Prod.snd D₀ E₀
  mapHor M := M.2
  mapSq α _ _ hf hg := by subst hf hg; exact α.2
  mapSq_id _ := rfl
  mapSq_vcomp _ _ _ _ _ _ h k := by subst h k; rfl
  mapUnit _ := GlobularIso.refl _
  mapHcomp _ _ := GlobularIso.refl _
  mapUnit_naturality f := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
    rfl
  mapHcomp_naturality α β := by
    simp only [GlobularIso.refl_hom, DoubleCategory.vcomp_id, DoubleCategory.id_vcomp]
    rfl
  map_associator M N P := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.gcomp_id,
      DoubleCategory.id_gcomp]
    rfl
  map_leftUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]
    rfl
  map_rightUnitor M := by
    simp only [GlobularIso.refl_hom, DoubleCategory.hcompSq_id, DoubleCategory.id_gcomp]
    rfl

variable {D₀ E₀}

@[simp] theorem fst_obj (A : D₀ × E₀) : (fst D₀ E₀).obj A = A.1 := rfl
@[simp] theorem fst_map {A B : D₀ × E₀} (f : A ⟶ B) : (fst D₀ E₀).map f = f.1 := rfl
@[simp] theorem fst_mapHor {A B : D₀ × E₀} (M : Hor A B) : (fst D₀ E₀).mapHor M = M.1 := rfl
/-- `π₁` on a square, over the literal boundary: the first component. -/
@[simp] theorem fst_mapSq {A B C D : D₀ × E₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) : (fst D₀ E₀).mapSq α rfl rfl = α.1 := rfl
@[simp] theorem fst_mapUnit (A : D₀ × E₀) : (fst D₀ E₀).mapUnit A = GlobularIso.refl _ := rfl
@[simp] theorem fst_mapHcomp {A B C : D₀ × E₀} (M : Hor A B) (N : Hor B C) :
    (fst D₀ E₀).mapHcomp M N = GlobularIso.refl _ := rfl

@[simp] theorem snd_obj (A : D₀ × E₀) : (snd D₀ E₀).obj A = A.2 := rfl
@[simp] theorem snd_map {A B : D₀ × E₀} (f : A ⟶ B) : (snd D₀ E₀).map f = f.2 := rfl
@[simp] theorem snd_mapHor {A B : D₀ × E₀} (M : Hor A B) : (snd D₀ E₀).mapHor M = M.2 := rfl
/-- `π₂` on a square, over the literal boundary: the second component. -/
@[simp] theorem snd_mapSq {A B C D : D₀ × E₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) : (snd D₀ E₀).mapSq α rfl rfl = α.2 := rfl
@[simp] theorem snd_mapUnit (A : D₀ × E₀) : (snd D₀ E₀).mapUnit A = GlobularIso.refl _ := rfl
@[simp] theorem snd_mapHcomp {A B C : D₀ × E₀} (M : Hor A B) (N : Hor B C) :
    (snd D₀ E₀).mapHcomp M N = GlobularIso.refl _ := rfl

end Projections

section Pairing

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-- The pairing `(F, G) : K → D × E` of two double functors `F : K → D`, `G : K → E` (the node: "a
double functor into `D × E` is a pair of double functors"): Mathlib's `Functor.prod'` on objects and
vertical 1-morphisms, `M ↦ (F M, G M)` on horizontal 1-cells, `α ↦ (F α, G α)` on squares (each over
the projected boundary), with the constraints `((F, G))_U = (F_U, G_U)` and `((F, G))_⊙ = (F_⊙, G_⊙)`
(`GlobularIso.prod`). Every axiom is the pair of the axioms of `F` and `G`, the squares of `D × E`
being pairs and "then" componentwise. -/
def pair (F : DoubleFunctor K₀ D₀) (G : DoubleFunctor K₀ E₀) : DoubleFunctor K₀ (D₀ × E₀) where
  toFunctor := F.toFunctor.prod' G.toFunctor
  mapHor M := (F.mapHor M, G.mapHor M)
  mapSq α _ _ hf hg :=
    (F.mapSq α (congrArg Prod.fst hf) (congrArg Prod.fst hg),
      G.mapSq α (congrArg Prod.snd hf) (congrArg Prod.snd hg))
  mapSq_id M := Prod.ext (F.mapSq_id M) (G.mapSq_id M)
  mapSq_vcomp α β hf hg _ _ h k :=
    Prod.ext (F.mapSq_vcomp α β hf hg (congrArg Prod.fst h) (congrArg Prod.fst k))
      (G.mapSq_vcomp α β hf hg (congrArg Prod.snd h) (congrArg Prod.snd k))
  mapUnit A := GlobularIso.prod (F.mapUnit A) (G.mapUnit A)
  mapHcomp M N := GlobularIso.prod (F.mapHcomp M N) (G.mapHcomp M N)
  mapUnit_naturality f := Prod.ext (F.mapUnit_naturality f) (G.mapUnit_naturality f)
  mapHcomp_naturality α β := Prod.ext (F.mapHcomp_naturality α β) (G.mapHcomp_naturality α β)
  map_associator M N P := Prod.ext (F.map_associator M N P) (G.map_associator M N P)
  map_leftUnitor M := Prod.ext (F.map_leftUnitor M) (G.map_leftUnitor M)
  map_rightUnitor M := Prod.ext (F.map_rightUnitor M) (G.map_rightUnitor M)

variable (F : DoubleFunctor K₀ D₀) (G : DoubleFunctor K₀ E₀)

@[simp] theorem pair_obj (A : K₀) : (pair F G).obj A = (F.obj A, G.obj A) := rfl
@[simp] theorem pair_map {A B : K₀} (f : A ⟶ B) : (pair F G).map f = (F.map f, G.map f) := rfl
@[simp] theorem pair_mapHor {A B : K₀} (M : Hor A B) :
    (pair F G).mapHor M = (F.mapHor M, G.mapHor M) := rfl
/-- `(F, G)` on a square, over the literal boundary: the pair of the images. -/
@[simp] theorem pair_mapSq {A B C D : K₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) : (pair F G).mapSq α rfl rfl = (F.mapSq α rfl rfl, G.mapSq α rfl rfl) := rfl
@[simp] theorem pair_mapUnit (A : K₀) :
    (pair F G).mapUnit A = GlobularIso.prod (F.mapUnit A) (G.mapUnit A) := rfl
@[simp] theorem pair_mapHcomp {A B C : K₀} (M : Hor A B) (N : Hor B C) :
    (pair F G).mapHcomp M N = GlobularIso.prod (F.mapHcomp M N) (G.mapHcomp M N) := rfl

end Pairing

end DoubleFunctor

/-! ### (P1): `H(D × E) = H(D) × H(E)` -/

namespace DoubleCategory.Horizontal

section Shapes

/-! Four shapes of equations in any bicategory, the forms the five pseudofunctor axioms take when
the unit and composition constraints are identities (`Iso.refl`); each is `by simp`. They are proved
once and used componentwise for `toProd` and `ofProd` below: after `Prod.ext`, each component goal is
definitionally one of these shapes in `H(D)` or `H(E)`, which `exact` sees by unfolding the
componentwise definitions (no `simp` in `H(D × E)` is needed). -/

variable {B : Type u₃} [Bicategory.{w₃, v₃} B]

private theorem eq_id_comp_comp_id {a b : B} {f g : a ⟶ b} (x : f ⟶ g) : x = 𝟙 f ≫ (x ≫ 𝟙 g) := by
  simp

private theorem associator_hom_shape {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Bicategory.associator f g h).hom =
      𝟙 ((f ≫ g) ≫ h) ≫ (Bicategory.whiskerRight (𝟙 (f ≫ g)) h ≫
        ((Bicategory.associator f g h).hom ≫
          (Bicategory.whiskerLeft f (𝟙 (g ≫ h)) ≫ 𝟙 (f ≫ g ≫ h)))) := by
  simp

private theorem leftUnitor_hom_shape {a b : B} (f : a ⟶ b) :
    (Bicategory.leftUnitor f).hom =
      𝟙 (𝟙 a ≫ f) ≫ (Bicategory.whiskerRight (𝟙 (𝟙 a)) f ≫ (Bicategory.leftUnitor f).hom) := by
  simp

private theorem rightUnitor_hom_shape {a b : B} (f : a ⟶ b) :
    (Bicategory.rightUnitor f).hom =
      𝟙 (f ≫ 𝟙 b) ≫ (Bicategory.whiskerLeft f (𝟙 (𝟙 b)) ≫ (Bicategory.rightUnitor f).hom) := by
  simp

end Shapes

variable (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  (E₀ : Type u₂) [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- The 0-cells of `H(D × E)` are the pairs of a 0-cell of `H(D)` and one of `H(E)`. -/
@[simps]
def prodEquiv : Horizontal (D₀ × E₀) ≃ Horizontal D₀ × Horizontal E₀ where
  toFun a := (⟨a.as.1⟩, ⟨a.as.2⟩)
  invFun p := ⟨(p.1.as, p.2.as)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- (P1), one direction: the strict pseudofunctor `H(D × E) → H(D) × H(E)` (Shulman line 1680: "the
functor `H` evidently preserves products"), the identity on everything: a 0-cell `(A, A')` goes to
the pair of 0-cells, a 1-cell `(M, M')` to the pair of 1-cells, a globular square `(α, α')` to the pair
of globular squares. Its unit and composition constraints are identities because the units,
composites, whiskerings, associator and unitors of `H(D × E)` are by definition the pairs of those of
`H(D)` and `H(E)`, which are those of Mathlib's product bicategory `CategoryTheory.Bicategory.prod`
(node `mathlib_product_bicategory`); so every pseudofunctor axiom holds componentwise (`Prod.ext`,
then each component is one of the four shapes above by unfolding). Inverse: `ofProd`. -/
def toProd : StrictPseudofunctor (Horizontal (D₀ × E₀)) (Horizontal D₀ × Horizontal E₀) where
  obj a := (⟨a.as.1⟩, ⟨a.as.2⟩)
  map M := (M.1, M.2)
  map₂ η := (η.1, η.2)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intros; apply Prod.ext
    · exact eq_id_comp_comp_id (B := Horizontal D₀) _
    · exact eq_id_comp_comp_id (B := Horizontal E₀) _
  map₂_whisker_right := by
    intros; apply Prod.ext
    · exact eq_id_comp_comp_id (B := Horizontal D₀) _
    · exact eq_id_comp_comp_id (B := Horizontal E₀) _
  map₂_associator := by
    intro a b c d f g h; apply Prod.ext
    · exact associator_hom_shape (B := Horizontal D₀) (a := ⟨a.as.1⟩) (b := ⟨b.as.1⟩)
        (c := ⟨c.as.1⟩) (d := ⟨d.as.1⟩) f.1 g.1 h.1
    · exact associator_hom_shape (B := Horizontal E₀) (a := ⟨a.as.2⟩) (b := ⟨b.as.2⟩)
        (c := ⟨c.as.2⟩) (d := ⟨d.as.2⟩) f.2 g.2 h.2
  map₂_left_unitor := by
    intro a b f; apply Prod.ext
    · exact leftUnitor_hom_shape (B := Horizontal D₀) (a := ⟨a.as.1⟩) (b := ⟨b.as.1⟩) f.1
    · exact leftUnitor_hom_shape (B := Horizontal E₀) (a := ⟨a.as.2⟩) (b := ⟨b.as.2⟩) f.2
  map₂_right_unitor := by
    intro a b f; apply Prod.ext
    · exact rightUnitor_hom_shape (B := Horizontal D₀) (a := ⟨a.as.1⟩) (b := ⟨b.as.1⟩) f.1
    · exact rightUnitor_hom_shape (B := Horizontal E₀) (a := ⟨a.as.2⟩) (b := ⟨b.as.2⟩) f.2
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- (P1), the other direction: the strict pseudofunctor `H(D) × H(E) → H(D × E)`, the identity on
everything (a pair of 0-cells to the 0-cell of the pair, a pair of 1-cells to the pair as a 1-cell of
`D × E`, a pair of globular squares to the pair as a square of `D × E`), with identity constraints and
every axiom componentwise as for `toProd`, of which it is the inverse on 0-cells, 1-cells and 2-cells
(`toProd_ofProd_obj`, `ofProd_toProd_obj`, ...). It is the identification through which the tensor
product `⊗ : D × D → D` of a monoidal double category gives `H(⊗) : H(D) × H(D) → H(D)` (nodes
`shulman_symmetric_4_1`, `shulman_symmetric_5_1`). -/
def ofProd : StrictPseudofunctor (Horizontal D₀ × Horizontal E₀) (Horizontal (D₀ × E₀)) where
  obj p := ⟨(p.1.as, p.2.as)⟩
  map M := (M.1, M.2)
  map₂ η := (η.1, η.2)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intros; apply Prod.ext
    · exact eq_id_comp_comp_id (B := Horizontal D₀) _
    · exact eq_id_comp_comp_id (B := Horizontal E₀) _
  map₂_whisker_right := by
    intros; apply Prod.ext
    · exact eq_id_comp_comp_id (B := Horizontal D₀) _
    · exact eq_id_comp_comp_id (B := Horizontal E₀) _
  map₂_associator := by
    intros; apply Prod.ext
    · exact associator_hom_shape (B := Horizontal D₀) _ _ _
    · exact associator_hom_shape (B := Horizontal E₀) _ _ _
  map₂_left_unitor := by
    intros; apply Prod.ext
    · exact leftUnitor_hom_shape (B := Horizontal D₀) _
    · exact leftUnitor_hom_shape (B := Horizontal E₀) _
  map₂_right_unitor := by
    intros; apply Prod.ext
    · exact rightUnitor_hom_shape (B := Horizontal D₀) _
    · exact rightUnitor_hom_shape (B := Horizontal E₀) _
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

variable {D₀ E₀}

@[simp] theorem toProd_obj (a : Horizontal (D₀ × E₀)) :
    (toProd D₀ E₀).obj a = (⟨a.as.1⟩, ⟨a.as.2⟩) := rfl
@[simp] theorem toProd_map {a b : Horizontal (D₀ × E₀)} (M : a ⟶ b) :
    (toProd D₀ E₀).map M = (M.1, M.2) := rfl
@[simp] theorem toProd_map₂ {a b : Horizontal (D₀ × E₀)} {M N : a ⟶ b} (η : M ⟶ N) :
    (toProd D₀ E₀).map₂ η = (η.1, η.2) := rfl
@[simp] theorem toProd_mapId (a : Horizontal (D₀ × E₀)) :
    (toProd D₀ E₀).mapId a = Iso.refl _ := rfl
@[simp] theorem toProd_mapComp {a b c : Horizontal (D₀ × E₀)} (M : a ⟶ b) (N : b ⟶ c) :
    (toProd D₀ E₀).mapComp M N = Iso.refl _ := rfl

@[simp] theorem ofProd_obj (p : Horizontal D₀ × Horizontal E₀) :
    (ofProd D₀ E₀).obj p = ⟨(p.1.as, p.2.as)⟩ := rfl
@[simp] theorem ofProd_map {p q : Horizontal D₀ × Horizontal E₀} (M : p ⟶ q) :
    (ofProd D₀ E₀).map M = (M.1, M.2) := rfl
@[simp] theorem ofProd_map₂ {p q : Horizontal D₀ × Horizontal E₀} {M N : p ⟶ q} (η : M ⟶ N) :
    (ofProd D₀ E₀).map₂ η = (η.1, η.2) := rfl
@[simp] theorem ofProd_mapId (p : Horizontal D₀ × Horizontal E₀) :
    (ofProd D₀ E₀).mapId p = Iso.refl _ := rfl
@[simp] theorem ofProd_mapComp {p q r : Horizontal D₀ × Horizontal E₀} (M : p ⟶ q) (N : q ⟶ r) :
    (ofProd D₀ E₀).mapComp M N = Iso.refl _ := rfl

/-- `toProd` and `ofProd` are mutually inverse on 0-cells. -/
theorem ofProd_toProd_obj (a : Horizontal (D₀ × E₀)) :
    (ofProd D₀ E₀).obj ((toProd D₀ E₀).obj a) = a := rfl
theorem toProd_ofProd_obj (p : Horizontal D₀ × Horizontal E₀) :
    (toProd D₀ E₀).obj ((ofProd D₀ E₀).obj p) = p := rfl
/-- `toProd` and `ofProd` are mutually inverse on 1-cells. -/
theorem ofProd_toProd_map {a b : Horizontal (D₀ × E₀)} (M : a ⟶ b) :
    (ofProd D₀ E₀).map ((toProd D₀ E₀).map M) = M := rfl
theorem toProd_ofProd_map {p q : Horizontal D₀ × Horizontal E₀} (M : p ⟶ q) :
    (toProd D₀ E₀).map ((ofProd D₀ E₀).map M) = M := rfl
/-- `toProd` and `ofProd` are mutually inverse on 2-cells. -/
theorem ofProd_toProd_map₂ {a b : Horizontal (D₀ × E₀)} {M N : a ⟶ b} (η : M ⟶ N) :
    (ofProd D₀ E₀).map₂ ((toProd D₀ E₀).map₂ η) = η := rfl
theorem toProd_ofProd_map₂ {p q : Horizontal D₀ × Horizontal E₀} {M N : p ⟶ q} (η : M ⟶ N) :
    (toProd D₀ E₀).map₂ ((ofProd D₀ E₀).map₂ η) = η := rfl

theorem toProd_obj_eq_prodEquiv (a : Horizontal (D₀ × E₀)) :
    (toProd D₀ E₀).obj a = prodEquiv D₀ E₀ a := rfl
theorem ofProd_obj_eq_prodEquiv_symm (p : Horizontal D₀ × Horizontal E₀) :
    (ofProd D₀ E₀).obj p = (prodEquiv D₀ E₀).symm p := rfl

end DoubleCategory.Horizontal

end Cattrace
