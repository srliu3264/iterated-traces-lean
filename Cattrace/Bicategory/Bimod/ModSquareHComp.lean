import Cattrace.Bicategory.Bimod.ModSquare
import Cattrace.Bicategory.Bimod.SquareTensor

/-!
# Horizontal composition of squares of `Mod(C)`: functorial, and Mathlib's on globular squares

DAG node `lem_mod_double_category_hcomp_functorial`, one of the proofs the definition node
`def_mod_double_category` needs (AGENTS.md §5: a proof a definition needs is a named theorem of its
own, stated over the raw data the definition is built from — `Mon C`, `Bimod`, `tensorBimod`, the
coequalizer maps, the squares of `Cattrace.Bicategory.Bimod.ModSquare` and the horizontal composite
of `Cattrace.Bicategory.Bimod.SquareTensor` — and never over the definition, so that the definition
can refer to it without a cycle). Source: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.4,
lines 251-256 (the double category `Mod`: "as 2-morphisms equivariant bimodule maps"), and
Definition 2.1, lines 140-180 (`⊙ : D₁ ×_{D₀} D₁ → D₁` a functor) with lines 206-214 (the horizontal
composition of 2-morphisms and the interchange law, "by the functoriality of `⊙`"); Mathlib
`Mathlib/CategoryTheory/Monoidal/Bimod.lean` lines 355-420 (`Bimod.whiskerLeft`, `Bimod.whiskerRight`
as `colimMap`s: the globular case) and 748-923 (`whiskerLeft_id_bimod`, `id_whiskerRight_bimod`,
`whiskerLeft_comp_bimod`, `comp_whiskerRight_bimod`, `whisker_exchange_bimod`: its functoriality).

Let `C` be a monoidal category with coequalizers preserved by tensoring on either side (the
hypotheses of `Bimod.monBicategory`), `A B D A' B' D' A'' B'' D''` monoid objects, and let
`α : Square f g M M'` be a square over the monoid homomorphisms `(f : A ⟶ A', g : B ⟶ B')` and
`β : Square g h N N'` a square over `(g, h : D ⟶ D')` (`Cattrace.Bimod.Square`, node
`lem_mod_double_category_squares`), with the common vertical side `g`. This module provides:

* `Cattrace.Bimod.Square.hcomp α β : Square f h (M.tensorBimod N) (M'.tensorBimod N')`, the
  horizontal composite `α ⊙ β` (Shulman's `β ⊙ α`, lines 206-210): the square whose underlying
  morphism is `Cattrace.Bimod.squareTensor α.hom β.hom _ _` (node `lem_bimod_square_tensor_descends`),
  the morphism of coequalizers induced by `α ⊗ β`, equivariant over `(f, h)` by `squareTensor_actLeft`
  and `squareTensor_actRight` of that module. Its defining property is `π_hcomp_hom`:
  `π_{M,N} ≫ (α ⊙ β).hom = (α.hom ⊗ₘ β.hom) ≫ π_{M',N'}`. Its boundary is `(f, h)`, so
  `S(α ⊙ β) = S(α)` and `T(α ⊙ β) = T(β)` are its type.
* (1) `hcomp_vcomp`, the interchange law: for further squares `α' : Square f' g' M' M''` and
  `β' : Square g' h' N' N''`, `(α ∘ α') ⊙ (β ∘ β') = (α ⊙ β) ∘ (α' ⊙ β')` as squares over
  `(f ≫ f', h ≫ h')`, stated for any boundaries `f'' = f ≫ f'`, `g'' = g ≫ g'`, `h'' = h ≫ h'` of
  the vertical composites (the shape of `Cattrace.DoubleCategory.hcompSq_vcomp`, module
  `Cattrace.DoubleCategory.Basic`, which `def_mod_double_category` fills with it); `hcomp_comp` is
  its instance with the literal boundaries.
* (2) `hcomp_id`: `1_M ⊙ 1_N = 1_{M ⊙ N}` (the shape of `Cattrace.DoubleCategory.hcompSq_id`).
  With (1), `⊙` is a functor `D₁ ×_{D₀} D₁ → D₁`.
* (3) agreement with Mathlib on globular squares, `f`, `g`, `h` identities (`Square.ofHom` turns a
  bimodule map `Bimod.Hom` into a square over identities, `Square.id M = ofHom (𝟙 M)`):
  `hcomp_ofHom_ofHom`, `α ⊙ β = whiskerRight α N ≫ whiskerLeft M' β`, the horizontal composite of
  2-cells of `Bimod.monBicategory`; `hcomp_ofHom_id`, `α ⊙ 1_N = whiskerRight α N`;
  `hcomp_id_ofHom`, `1_M ⊙ β = whiskerLeft M β`; and `hcomp_ofHom_ofHom'`, `α ⊙ β` as
  `whiskerLeft M β ≫ whiskerRight α N'` (Mathlib's `whisker_exchange_bimod`). So the horizontal
  bicategory of `Mod(C)` (`def_horizontal_bicategory`: whiskering is `⊙` with an identity square,
  horizontal composition of 2-cells the `⊙` of two globular squares) has the whiskerings of
  `Bimod.monBicategory`.

All of it is proved: (1) and (2) by `Square.ext` and `coequalizer.hom_ext` from `π_hcomp_hom` and
the functoriality of `⊗`; (3) from `squareTensor_whiskerRight_whiskerLeft` of `SquareTensor.lean`
and Mathlib's `whiskerLeft_id_bimod`, `id_whiskerRight_bimod`, `whisker_exchange_bimod`. Mathlib
itself proves the globular case only (bimodule maps over identity monoid morphisms): nothing for
squares with non-identity vertical boundaries (searches recorded in the node).

## Conventions

Composition is diagrammatic (`f ≫ g` is `f` then `g`), as everywhere in this project and in Mathlib;
`M.tensorBimod N : Bimod A D` for `M : Bimod A B`, `N : Bimod B D` is the project's `M ⊙ N`
(Shulman's `N ⊙ M`), so `hcomp α β` is Shulman's `β ⊙ α`. A square's boundary morphisms are
morphisms of `Mon C`, used through `.hom`; `squareTensor` of `SquareTensor.lean` takes the plain
morphisms `f.hom`, `g.hom`, `h.hom` of `C` (it needs nothing of the monoid structure). The vertical
composite `vcomp α β hf hg` takes the boundary of the composite with the proofs that it is the
composite (`ModSquare.lean`, "Conventions"; `Cattrace.DoubleCategoryStruct.vcomp`), so that (1) is an
equation in one type `Square f'' h'' (M ⊙ N) (M'' ⊙ N'')` without transport of squares. The class
`Cattrace.DoubleCategory` is not imported: this module is stated over the raw data only, and
`def_mod_double_category` reads the fields off these theorems.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

namespace Square

variable {A B D A' B' D' A'' B'' D'' : Mon C}

/-- **The horizontal composite `α ⊙ β` of two squares of `Mod(C)`** (Shulman, lines 206-210, his
`β ⊙ α`; node `lem_mod_double_category_hcomp_functorial`, the `⊙` on squares of
`def_mod_double_category`): for `α : Square f g M M'` over `(f, g)` and `β : Square g h N N'` over
`(g, h)`, the square `M ⊙ N → M' ⊙ N'` over `(f, h)` whose underlying morphism is
`squareTensor α.hom β.hom _ _` (node `lem_bimod_square_tensor_descends`), the morphism of
coequalizers `(M.tensorBimod N).X ⟶ (M'.tensorBimod N').X` induced by `α.hom ⊗ₘ β.hom`, which
descends because `α` is right-equivariant and `β` left-equivariant along the same `g`
(`α.right_act_hom`, `β.left_act_hom`). It is equivariant over `(f, h)` by `squareTensor_actLeft`
(from `α.left_act_hom`) and `squareTensor_actRight` (from `β.right_act_hom`). Characterized by
`π_hcomp_hom`: `π_{M,N} ≫ (α ⊙ β).hom = (α.hom ⊗ₘ β.hom) ≫ π_{M',N'}`. In `Mod` (rings):
`(α ⊙ β)(m ⊗ n) = α(m) ⊗ β(n)`. -/
@[simps]
noncomputable def hcomp {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {M : Bimod A B} {N : Bimod B D}
    {M' : Bimod A' B'} {N' : Bimod B' D'} (α : Square f g M M') (β : Square g h N N') :
    Square f h (M.tensorBimod N) (M'.tensorBimod N') where
  hom := squareTensor α.hom β.hom α.right_act_hom β.left_act_hom
  left_act_hom :=
    squareTensor_actLeft α.hom β.hom α.left_act_hom α.right_act_hom β.left_act_hom
  right_act_hom :=
    squareTensor_actRight α.hom β.hom α.right_act_hom β.left_act_hom β.right_act_hom

/-- The defining equation of `α ⊙ β` (`π_squareTensor` read on the square):
`π_{M,N} ≫ (α ⊙ β).hom = (α.hom ⊗ₘ β.hom) ≫ π_{M',N'}`, with `π` the coequalizer projection of
`tensorBimod`. The equations (1) and (2) below are proved from it after `coequalizer.hom_ext`. -/
@[reassoc (attr := simp)]
theorem π_hcomp_hom {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {M : Bimod A B} {N : Bimod B D}
    {M' : Bimod A' B'} {N' : Bimod B' D'} (α : Square f g M M') (β : Square g h N N') :
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ≫ (hcomp α β).hom =
      (α.hom ⊗ₘ β.hom) ≫
        coequalizer.π (M'.actRight ▷ N'.X) ((α_ M'.X B'.X N'.X).hom ≫ (M'.X ◁ N'.actLeft)) :=
  π_squareTensor α.hom β.hom α.right_act_hom β.left_act_hom

/-- **(1) The interchange law** (Shulman lines 211-214, "by the functoriality of `⊙`"; node (1)):
for `α : Square f g M₁ N₁`, `β : Square g h M₂ N₂` and further squares `α' : Square f' g' N₁ P₁`,
`β' : Square g' h' N₂ P₂`, `(α ∘ α') ⊙ (β ∘ β') = (α ⊙ β) ∘ (α' ⊙ β')` as squares
`M₁ ⊙ M₂ → P₁ ⊙ P₂` over `(f ≫ f', h ≫ h')`, stated for any boundaries `f'' = f ≫ f'`,
`g'' = g ≫ g'`, `h'' = h ≫ h'` of the vertical composites (the shape of
`Cattrace.DoubleCategory.hcompSq_vcomp`).

Proof (node step (1)). A square is determined by its underlying morphism (`Square.ext`), and both
underlying morphisms are maps out of the coequalizer `(M₁ ⊙ M₂).X`, so by `coequalizer.hom_ext` it
suffices to compare their composites with `π_{M₁,M₂}`. Left side:
`π ≫ ((α ∘ α') ⊙ (β ∘ β')).hom = ((α.hom ≫ α'.hom) ⊗ₘ (β.hom ≫ β'.hom)) ≫ π_{P₁,P₂}`
(`vcomp_hom`, `π_hcomp_hom`). Right side:
`π ≫ (α ⊙ β).hom ≫ (α' ⊙ β').hom = (α.hom ⊗ₘ β.hom) ≫ π_{N₁,N₂} ≫ (α' ⊙ β').hom =
(α.hom ⊗ₘ β.hom) ≫ (α'.hom ⊗ₘ β'.hom) ≫ π_{P₁,P₂}` (`π_hcomp_hom` twice). The two agree by the
functoriality of `⊗` (`tensorHom_comp_tensorHom`). The boundaries compose as `(f ≫ f', h ≫ h')` by
the types (`lem_mod_double_category_squares` (1)). -/
theorem hcomp_vcomp {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {f' : A' ⟶ A''} {g' : B' ⟶ B''}
    {h' : D' ⟶ D''} {f'' : A ⟶ A''} {g'' : B ⟶ B''} {h'' : D ⟶ D''}
    {M₁ : Bimod A B} {M₂ : Bimod B D} {N₁ : Bimod A' B'} {N₂ : Bimod B' D'}
    {P₁ : Bimod A'' B''} {P₂ : Bimod B'' D''}
    (α : Square f g M₁ N₁) (β : Square g h M₂ N₂) (α' : Square f' g' N₁ P₁)
    (β' : Square g' h' N₂ P₂) (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (hh : h ≫ h' = h'') :
    hcomp (vcomp α α' hf hg) (vcomp β β' hg hh) = vcomp (hcomp α β) (hcomp α' β') hf hh := by
  ext
  apply coequalizer.hom_ext
  simp only [vcomp_hom, π_hcomp_hom, π_hcomp_hom_assoc, tensorHom_comp_tensorHom_assoc]

/-- The interchange law over the literal composite boundaries `(f ≫ f', h ≫ h')`
(`Square.comp α α' = vcomp α α' rfl rfl`): the instance `rfl rfl rfl` of `hcomp_vcomp`. -/
theorem hcomp_comp {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {f' : A' ⟶ A''} {g' : B' ⟶ B''}
    {h' : D' ⟶ D''} {M₁ : Bimod A B} {M₂ : Bimod B D} {N₁ : Bimod A' B'} {N₂ : Bimod B' D'}
    {P₁ : Bimod A'' B''} {P₂ : Bimod B'' D''}
    (α : Square f g M₁ N₁) (β : Square g h M₂ N₂) (α' : Square f' g' N₁ P₁)
    (β' : Square g' h' N₂ P₂) :
    hcomp (comp α α') (comp β β') = comp (hcomp α β) (hcomp α' β') :=
  hcomp_vcomp α β α' β' rfl rfl rfl

/-- **(2) `⊙` preserves identity squares**: `1_M ⊙ 1_N = 1_{M ⊙ N}` (node (2); the shape of
`Cattrace.DoubleCategory.hcompSq_id`). With `hcomp_vcomp`, `⊙` is a functor `D₁ ×_{D₀} D₁ → D₁`
with `S(α ⊙ β) = S(α)`, `T(α ⊙ β) = T(β)` (Shulman Definition 2.1, line 146).

Proof (node step (2)). By `Square.ext` and `coequalizer.hom_ext`:
`π ≫ (1_M ⊙ 1_N).hom = (𝟙 ⊗ₘ 𝟙) ≫ π = π = π ≫ 𝟙` (`π_hcomp_hom`, `tensorHom_id` and
`id_whiskerRight` for `𝟙 ⊗ₘ 𝟙 = 𝟙`, `id_comp`, `comp_id`), so `(1_M ⊙ 1_N).hom = 𝟙 = (1_{M ⊙ N}).hom`.
(`comp_id` is applied by `exact`: after `Bimod.tensorBimod_X` the identity is `𝟙 (TensorBimod.X M N)`,
which `simp` does not unify with the codomain `coequalizer _ _` of `π`.) -/
@[simp]
theorem hcomp_id (M : Bimod A B) (N : Bimod B D) :
    hcomp (id M) (id N) = id (M.tensorBimod N) := by
  ext
  apply coequalizer.hom_ext
  simp only [_root_.Bimod.tensorBimod_X, hcomp_hom, Mon.id_hom', id_hom, π_squareTensor, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  exact (Category.comp_id _).symm

section Globular

variable {M M' : Bimod A B} {N N' : Bimod B D}

/-- **(3) Agreement with Mathlib, horizontal composition of 2-cells**: for bimodule maps
`α : M ⟶ M'` and `β : N ⟶ N'` (globular squares `ofHom α`, `ofHom β` over identities),
`α ⊙ β = Bimod.whiskerRight α N ≫ Bimod.whiskerLeft M' β` as globular squares `M ⊙ N → M' ⊙ N'`
(node (3)), the horizontal composite `α ▷ N ≫ M' ◁ β` of 2-cells of `Bimod.monBicategory`. Hence
the horizontal bicategory of `Mod(C)` has the horizontal composition of 2-cells of
`Bimod.monBicategory`, and with `hcomp_ofHom_id`, `hcomp_id_ofHom` its whiskerings.

Proof (node step (3)). Both sides are squares over `(𝟙 A, 𝟙 D)` with the same underlying morphism
(`Square.ext`): `π ≫ (α ⊙ β).hom = (α.hom ⊗ₘ β.hom) ≫ π' = (α.hom ▷ N.X) ≫ (M'.X ◁ β.hom) ≫ π'`
(`π_hcomp_hom`, `tensorHom_def`), which is `π ≫ (whiskerRight α N ≫ whiskerLeft M' β).hom`, since
Mathlib's `whiskerRight α N` and `whiskerLeft M' β` are the `colimMap`s of `parallelPairHom`s with
target components `α.hom ▷ N.X` and `M'.X ◁ β.hom` (`Bimod.lean` lines 355, 390; `ι_colimMap`,
`parallelPairHom_app_one`); `coequalizer.hom_ext` (the uniqueness clause `squareTensor_unique`).
This is `squareTensor_whiskerRight_whiskerLeft` of `SquareTensor.lean`, whose `g = 𝟙 B.X` is
`(𝟙 B).hom` definitionally. -/
@[simp]
theorem hcomp_ofHom_ofHom (α : M ⟶ M') (β : N ⟶ N') :
    hcomp (ofHom α) (ofHom β) =
      ofHom (_root_.Bimod.whiskerRight α N ≫ _root_.Bimod.whiskerLeft M' β) := by
  ext
  exact squareTensor_whiskerRight_whiskerLeft α β

/-- **(3) Agreement with Mathlib, right whiskering**: for a bimodule map `α : M ⟶ M'` and
`N : Bimod B D`, `α ⊙ 1_N = Bimod.whiskerRight α N` as globular squares `M ⊙ N → M' ⊙ N` (node (3)).

Proof (node step (3)). `1_N = ofHom (𝟙 N)` (`ofHom_id`), so by `hcomp_ofHom_ofHom`
`α ⊙ 1_N = ofHom (whiskerRight α N ≫ whiskerLeft M' (𝟙 N)) = ofHom (whiskerRight α N)`
(Mathlib's `whiskerLeft_id_bimod`, `comp_id`). Directly, as the node says: `α ⊙ 1_N` is induced
by `α.hom ⊗ₘ 𝟙 = α.hom ▷ N.X`, the target component of the `colimMap` that is `whiskerRight α N`
(`Bimod.lean` line 390), so the two agree by the uniqueness in `coequalizer.hom_ext`. -/
@[simp]
theorem hcomp_ofHom_id (α : M ⟶ M') (N : Bimod B D) :
    hcomp (ofHom α) (id N) = ofHom (_root_.Bimod.whiskerRight α N) := by
  rw [← ofHom_id, hcomp_ofHom_ofHom, _root_.Bimod.whiskerLeft_id_bimod, Category.comp_id]

/-- **(3) Agreement with Mathlib, left whiskering**: for `M : Bimod A B` and a bimodule map
`β : N ⟶ N'`, `1_M ⊙ β = Bimod.whiskerLeft M β` as globular squares `M ⊙ N → M ⊙ N'` (node (3)).

Proof (node step (3)). `1_M = ofHom (𝟙 M)` (`ofHom_id`), so by `hcomp_ofHom_ofHom`
`1_M ⊙ β = ofHom (whiskerRight (𝟙 M) N ≫ whiskerLeft M β) = ofHom (whiskerLeft M β)`
(Mathlib's `id_whiskerRight_bimod`, `id_comp`). Directly: `1_M ⊙ β` is induced by
`𝟙 ⊗ₘ β.hom = M.X ◁ β.hom`, the target component of the `colimMap` that is `whiskerLeft M β`
(`Bimod.lean` line 355), so the two agree by the uniqueness in `coequalizer.hom_ext`. -/
@[simp]
theorem hcomp_id_ofHom (M : Bimod A B) (β : N ⟶ N') :
    hcomp (id M) (ofHom β) = ofHom (_root_.Bimod.whiskerLeft M β) := by
  rw [← ofHom_id, hcomp_ofHom_ofHom, _root_.Bimod.id_whiskerRight_bimod, Category.id_comp]

/-- **(3), the other order**: `α ⊙ β = Bimod.whiskerLeft M β ≫ Bimod.whiskerRight α N'` as well,
by `hcomp_ofHom_ofHom` and Mathlib's `whisker_exchange_bimod`
(`whiskerLeft M β ≫ whiskerRight α N' = whiskerRight α N ≫ whiskerLeft M' β`). -/
theorem hcomp_ofHom_ofHom' (α : M ⟶ M') (β : N ⟶ N') :
    hcomp (ofHom α) (ofHom β) =
      ofHom (_root_.Bimod.whiskerLeft M β ≫ _root_.Bimod.whiskerRight α N') := by
  rw [hcomp_ofHom_ofHom, ← _root_.Bimod.whisker_exchange_bimod]

end Globular

end Square

end Cattrace.Bimod
