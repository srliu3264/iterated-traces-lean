import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The squares of the double category `Mod(C)`

Let `C` be a monoidal category. The double category `Mod(C)` of monoids, monoid homomorphisms,
bimodules and equivariant maps (Shulman, *Constructing symmetric monoidal bicategories*,
`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`, Example 2.4,
lines 251-256: "as 2-morphisms equivariant bimodule maps"; DAG node `def_mod_double_category`) has
as *squares* the equivariant maps between bimodules over a pair of monoid homomorphisms. This
module defines them over Mathlib's raw data (`Mon C`, `Bimod A B`, `Bimod.regular`) and proves
what `def_mod_double_category`'s Lean needs of them, DAG node `lem_mod_double_category_squares`:

* `Cattrace.Bimod.Square f g M N`: for monoid homomorphisms `f : A ⟶ A'`, `g : B ⟶ B'` of `Mon C`
  and bimodules `M ∈ Bimod A B`, `M' ∈ Bimod A' B'`, a square `α : M → M'` over `(f, g)` is a
  morphism `α : M.X ⟶ M'.X` of `C` with `actLeft_M ≫ α = (f ⊗ α) ≫ actLeft_{M'}` and
  `actRight_M ≫ α = (α ⊗ g) ≫ actRight_{M'}` (Shulman's square (2.2) with top `M`, bottom `M'`,
  left `f`, right `g`);
* (1) the identity square `Square.id M` over `(𝟙 A, 𝟙 B)` and the vertical composite
  `Square.vcomp α β hf hg` over a boundary given with the proofs that it is the composite (the
  shape of `DoubleCategoryStruct.vcomp`), with `Square.comp α β = Square.vcomp α β rfl rfl` over
  the literal boundary `(f ≫ f', g ≫ g')`; the unit and associativity laws
  `Square.vcomp_id`, `Square.id_vcomp`, `Square.vcomp_assoc`, so that the squares with their
  boundaries form the category `D₁` of `Mod(C)`, the source and target `S`, `T` being the boundary
  indices `f`, `g` (functorial by the very types of `id` and `vcomp`);
* (2) the unit square `Square.unit f : U_A → U_B` over `(f, f)` of a monoid homomorphism
  `f : A ⟶ B`, between the regular bimodules, with underlying morphism `f.hom`
  (equivariant by `IsMonHom.mul_hom`);
* (3) `Square.unit_id` and `Square.unit_comp`: `U` is a functor `Mon C → D₁` with
  `S ∘ U = T ∘ U = 1` (the types);
* (4) `Square.globularEquiv : Square (𝟙 A) (𝟙 B) M N ≃ (M ⟶ N)`: a square over identities is
  exactly a bimodule map `Bimod.Hom M N` (`left_act_hom`, `right_act_hom`), compatibly with
  identities and composition (`Square.ofHom_id`, `Square.ofHom_comp`): the globular squares are
  the 2-cells of `Bimod.monBicategory`, with the same vertical composition.

Mathlib has the globular case only (`Mathlib/CategoryTheory/Monoidal/Bimod.lean` lines 106-145:
`Bimod.Hom`, `id'`, `comp`, the category instance; line 169: `regular`); the squares over
non-identity monoid homomorphisms are new.

## Conventions

Composition is diagrammatic (`f ≫ g` is `f` then `g`), as everywhere in this project and in Mathlib.
A square's boundary morphisms are morphisms `f : A ⟶ A'` of the category `Mon C` (the vertical
1-morphisms of `Mod(C)`), used through `f.hom : A.X ⟶ A'.X`; the equivariance equations are
written with the tensor of morphisms `f.hom ⊗ₘ α`, which for `f = 𝟙 A` is the whiskering
`A.X ◁ α` of Mathlib's `Bimod.Hom.left_act_hom`. The vertical composite takes the boundary of the
composite as an argument together with the proofs that it is the composite (`vcomp α β hf hg`),
as the double-category class of this project does (`Cattrace.DoubleCategoryStruct.vcomp`,
module `Cattrace.DoubleCategory.Basic`), so that the category laws are equations in one type
without transport of squares along equalities of boundaries. No coequalizers are needed here:
the horizontal composition of squares is `lem_bimod_square_tensor_descends`, a module of its own.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- A square of the double category `Mod(C)` (Shulman, Example 2.4, lines 251-256: "equivariant
bimodule maps"; his diagram (2.2), lines 182-190): for monoid homomorphisms `f : A ⟶ A'`,
`g : B ⟶ B'` in `Mon C` and bimodules `M ∈ Bimod A B`, `N ∈ Bimod A' B'`, a morphism
`hom : M.X ⟶ N.X` of `C` that is equivariant for the left actions along `f`,
`M.actLeft ≫ hom = (f.hom ⊗ₘ hom) ≫ N.actLeft`, and for the right actions along `g`,
`M.actRight ≫ hom = (hom ⊗ₘ g.hom) ≫ N.actRight`. For `C = ModuleCat k`: a `k`-linear map
`α : M → N` with `α(a m b) = f(a) α(m) g(b)`. The squares over `(𝟙 A, 𝟙 B)` are Mathlib's bimodule
maps `Bimod.Hom M N` (`Cattrace.Bimod.Square.globularEquiv`). DAG node
`lem_mod_double_category_squares`; the `Sq` of `def_mod_double_category`. -/
@[ext]
structure Square {A B A' B' : Mon C} (f : A ⟶ A') (g : B ⟶ B') (M : Bimod A B) (N : Bimod A' B')
    where
  /-- The underlying morphism of `C`. -/
  hom : M.X ⟶ N.X
  /-- Equivariance for the left actions along `f`. -/
  left_act_hom : M.actLeft ≫ hom = (f.hom ⊗ₘ hom) ≫ N.actLeft := by cat_disch
  /-- Equivariance for the right actions along `g`. -/
  right_act_hom : M.actRight ≫ hom = (hom ⊗ₘ g.hom) ≫ N.actRight := by cat_disch

attribute [reassoc (attr := simp)] Square.left_act_hom Square.right_act_hom

namespace Square

variable {A B A' B' A'' B'' : Mon C}

/-- The identity square `1_M` of a bimodule `M`, over `(𝟙 A, 𝟙 B)`: the identity 2-morphism of
`D₁` (Shulman line 216). Node `lem_mod_double_category_squares` (1): `actLeft ≫ 𝟙 = (𝟙 ⊗ 𝟙) ≫
actLeft` since `𝟙 ⊗ₘ 𝟙 = 𝟙` (`tensor_id`), and likewise on the right. -/
@[simps]
def id (M : Bimod A B) : Square (𝟙 A) (𝟙 B) M M where
  hom := 𝟙 M.X

/-- The vertical composite of `α : Square f g M N` and `β : Square f' g' N P`, over a boundary
`(f'', g'')` given with the proofs `hf : f ≫ f' = f''`, `hg : g ≫ g' = g''` that it is the
composite boundary (the shape of `Cattrace.DoubleCategoryStruct.vcomp`; the composite over the
literal boundary is `Square.comp α β = vcomp α β rfl rfl`). Its underlying morphism is
`α.hom ≫ β.hom`. Node (1): `actLeft_M ≫ α ≫ β = (f ⊗ α) ≫ actLeft_N ≫ β = (f ⊗ α) ≫ (f' ⊗ β) ≫
actLeft_P = ((f ≫ f') ⊗ (α ≫ β)) ≫ actLeft_P` by the functoriality of `⊗`
(`tensorHom_comp_tensorHom`); the right actions likewise with `g`, `g'`. -/
@[simps]
def vcomp {f : A ⟶ A'} {g : B ⟶ B'} {f' : A' ⟶ A''} {g' : B' ⟶ B''} {f'' : A ⟶ A''}
    {g'' : B ⟶ B''} {M : Bimod A B} {N : Bimod A' B'} {P : Bimod A'' B''}
    (α : Square f g M N) (β : Square f' g' N P) (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    Square f'' g'' M P where
  hom := α.hom ≫ β.hom
  left_act_hom := by
    subst hf
    rw [Mon.comp_hom', ← tensorHom_comp_tensorHom, Category.assoc, ← β.left_act_hom,
      α.left_act_hom_assoc]
  right_act_hom := by
    subst hg
    rw [Mon.comp_hom', ← tensorHom_comp_tensorHom, Category.assoc, ← β.right_act_hom,
      α.right_act_hom_assoc]

/-- The vertical composite over the literal composite boundary `(f ≫ f', g ≫ g')`
(Shulman lines 199-203, his `β ∘ α`). -/
abbrev comp {f : A ⟶ A'} {g : B ⟶ B'} {f' : A' ⟶ A''} {g' : B' ⟶ B''} {M : Bimod A B}
    {N : Bimod A' B'} {P : Bimod A'' B''} (α : Square f g M N) (β : Square f' g' N P) :
    Square (f ≫ f') (g ≫ g') M P :=
  vcomp α β rfl rfl

/-- `D₁` is a category, right unit law: `α ∘ 1_M = α`. Node (1): the category laws are those of
`C` on the underlying morphisms, by `Square.ext`. -/
@[simp]
theorem vcomp_id {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B} {N : Bimod A' B'}
    (α : Square f g M N) :
    vcomp α (id N) (Category.comp_id f) (Category.comp_id g) = α := by
  ext; simp

/-- `D₁` is a category, left unit law: `1_N ∘ α = α`. -/
@[simp]
theorem id_vcomp {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B} {N : Bimod A' B'}
    (α : Square f g M N) :
    vcomp (id M) α (Category.id_comp f) (Category.id_comp g) = α := by
  ext; simp

/-- `D₁` is a category, associativity of vertical composition (Shulman line 220), for any
boundaries of the partial and total composites (the shape of `Cattrace.DoubleCategory.vcomp_assoc`):
by `Square.ext` it is the associativity of `C`. -/
theorem vcomp_assoc {A₃ B₃ : Mon C} {f₁ : A ⟶ A'} {g₁ : B ⟶ B'} {f₂ : A' ⟶ A''} {g₂ : B' ⟶ B''}
    {f₃ : A'' ⟶ A₃} {g₃ : B'' ⟶ B₃} {M₁ : Bimod A B} {M₂ : Bimod A' B'} {M₃ : Bimod A'' B''}
    {M₄ : Bimod A₃ B₃} (α : Square f₁ g₁ M₁ M₂) (β : Square f₂ g₂ M₂ M₃) (γ : Square f₃ g₃ M₃ M₄)
    {f₁₂ : A ⟶ A''} {g₁₂ : B ⟶ B''} {f₂₃ : A' ⟶ A₃} {g₂₃ : B' ⟶ B₃} {f : A ⟶ A₃} {g : B ⟶ B₃}
    (h₁₂ : f₁ ≫ f₂ = f₁₂) (k₁₂ : g₁ ≫ g₂ = g₁₂) (h₂₃ : f₂ ≫ f₃ = f₂₃) (k₂₃ : g₂ ≫ g₃ = g₂₃)
    (h : f₁₂ ≫ f₃ = f) (k : g₁₂ ≫ g₃ = g) (h' : f₁ ≫ f₂₃ = f) (k' : g₁ ≫ g₂₃ = g) :
    vcomp (vcomp α β h₁₂ k₁₂) γ h k = vcomp α (vcomp β γ h₂₃ k₂₃) h' k' := by
  ext; simp

/-- The unit square `U_f : U_A → U_B` over `(f, f)` of a monoid homomorphism `f : A ⟶ B`
(Shulman line 217, `U` on vertical 1-morphisms), between the regular bimodules
`U_A = Bimod.regular A` and `U_B = Bimod.regular B`: its underlying morphism is `f.hom`. Node
`lem_mod_double_category_squares` (2): the regular bimodule has `actLeft = actRight = μ`, and a
monoid homomorphism satisfies `μ ≫ f = (f ⊗ f) ≫ μ` (`IsMonHom.mul_hom`), which is both
equivariance equations. -/
@[simps]
def unit (f : A ⟶ B) : Square f f (Bimod.regular A) (Bimod.regular B) where
  hom := f.hom
  left_act_hom := IsMonHom.mul_hom f.hom
  right_act_hom := IsMonHom.mul_hom f.hom

/-- `U` is a functor (node (3)): `U_{1_A} = 1_{U_A}` (Shulman line 218). -/
@[simp]
theorem unit_id (A : Mon C) : unit (𝟙 A) = id (Bimod.regular A) := by
  ext; rfl

/-- `U` is a functor (node (3)): `U_{g ∘ f} = U_g ∘ U_f`, for any `h = f ≫ g` (the shape of
`Cattrace.DoubleCategory.unitSq_comp`): the underlying morphism of `f ≫ g` is `f.hom ≫ g.hom`. -/
theorem unit_comp {f : A ⟶ A'} {g : A' ⟶ A''} {h : A ⟶ A''} (hfg : f ≫ g = h) :
    unit h = vcomp (unit f) (unit g) hfg hfg := by
  subst hfg; ext; rfl

section Globular

variable {M N P : Bimod A B}

/-- A square over identities is a bimodule map (node (4), one direction): for `f = 𝟙 A`,
`g = 𝟙 B` the equivariance equations are `Bimod.Hom.left_act_hom` and `right_act_hom`, since
`𝟙 ⊗ₘ α = A.X ◁ α` and `α ⊗ₘ 𝟙 = α ▷ B.X`. -/
@[simps]
def toHom (α : Square (𝟙 A) (𝟙 B) M N) : M ⟶ N where
  hom := α.hom
  left_act_hom := by rw [α.left_act_hom, Mon.id_hom', id_tensorHom]
  right_act_hom := by rw [α.right_act_hom, Mon.id_hom', tensorHom_id]

/-- A bimodule map is a square over identities (node (4), the other direction). -/
@[simps]
def ofHom (φ : M ⟶ N) : Square (𝟙 A) (𝟙 B) M N where
  hom := φ.hom
  left_act_hom := by rw [Mon.id_hom', id_tensorHom]; exact φ.left_act_hom
  right_act_hom := by rw [Mon.id_hom', tensorHom_id]; exact φ.right_act_hom

@[simp]
theorem toHom_ofHom (φ : M ⟶ N) : toHom (ofHom φ) = φ := rfl

@[simp]
theorem ofHom_toHom (α : Square (𝟙 A) (𝟙 B) M N) : ofHom (toHom α) = α := rfl

/-- Node (4): the squares of `Mod(C)` over `(𝟙 A, 𝟙 B)` are exactly Mathlib's bimodule maps
`M ⟶ N` (`Bimod.Hom`), the 2-cells of `Bimod.monBicategory`; the two maps are the identity on the
underlying morphism. -/
@[simps]
def globularEquiv : Square (𝟙 A) (𝟙 B) M N ≃ (M ⟶ N) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

/-- Node (4): the identity bimodule map is the identity square. -/
@[simp]
theorem ofHom_id : ofHom (𝟙 M) = id M := rfl

/-- Node (4): the composite of bimodule maps is the vertical composite of their squares, over
`(𝟙 A, 𝟙 B)` (the composition of the hom-category of globular squares, `gcomp`), so that the
globular squares have the same vertical composition as `Bimod.monBicategory`'s 2-cells. -/
@[simp]
theorem ofHom_comp (φ : M ⟶ N) (ψ : N ⟶ P) :
    ofHom (φ ≫ ψ) = vcomp (ofHom φ) (ofHom ψ) (Category.id_comp _) (Category.id_comp _) := rfl

/-- Node (4), the other way: `toHom` turns the vertical composite of globular squares into the
composite of bimodule maps. -/
@[simp]
theorem toHom_vcomp (α : Square (𝟙 A) (𝟙 B) M N) (β : Square (𝟙 A) (𝟙 B) N P) :
    toHom (vcomp α β (Category.id_comp _) (Category.id_comp _)) = toHom α ≫ toHom β := rfl

end Globular

end Square

end Cattrace.Bimod
