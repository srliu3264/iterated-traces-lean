import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Horizontal composition of squares of `Mod(C)`: the tensor of two equivariant maps descends

DAG node `lem_bimod_square_tensor_descends` (the proof the definition node `def_mod_double_category` needs for `⊙` on
squares, AGENTS.md §5). Source: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.4, lines 251-256 ("as 2-morphisms
equivariant bimodule maps"; `⊙` their horizontal composition), Definition 2.1 and lines 181-226 (`⊙` a functor
`D₁ ×_{D₀} D₁ → D₁`, so defined on all squares); the paper `iterated_traces.tex` lines 2254-2288 (horizontal composition of
`D(Cat_V)` on 2-morphisms); Mathlib `Mathlib/CategoryTheory/Monoidal/Bimod.lean` lines 355-420 (`whiskerLeft`, `whiskerRight`:
the globular case, which this module generalizes by inserting the boundary morphisms).

Let `C` be a monoidal category with coequalizers preserved by tensoring on either side (the hypotheses of `Bimod.monBicategory`),
`A A' B B' D D'` monoid objects (Mathlib's `Mon C`), `M ∈ Bimod A B`, `M' ∈ Bimod A' B'`, `N ∈ Bimod B D`, `N' ∈ Bimod B' D'`, and
`f : A.X ⟶ A'.X`, `g : B.X ⟶ B'.X`, `h : D.X ⟶ D'.X` morphisms of `C` (in `Mod(C)` the underlying morphisms of monoid
homomorphisms; the lemma needs nothing of the monoid structure of `f`, `g`, `h`, so they are plain morphisms here — a weaker
hypothesis; `def_mod_double_category` instantiates them at `f.hom` for `f : A ⟶ A'` in `Mon C`). For `α : M.X ⟶ M'.X`
equivariant over `(f, g)` and `β : N.X ⟶ N'.X` equivariant over `(g, h)` — the four equations
`M.actLeft ≫ α = (f ⊗ₘ α) ≫ M'.actLeft`, `M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight`, `N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft`,
`N.actRight ≫ β = (β ⊗ₘ h) ≫ N'.actRight`, composition in diagrammatic order —:

* `Cattrace.Bimod.squareTensor_sq₁`, `squareTensor_sq₂`: the pair `((α ⊗ₘ g) ⊗ₘ β, α ⊗ₘ β)` is a morphism of parallel pairs from
  `(M.actRight ▷ N.X, (α_ _ _ _).hom ≫ (M.X ◁ N.actLeft))` — the pair whose coequalizer is `(M.tensorBimod N).X` — to the same
  pair for `M', N'` (node steps 1-2; only the right equivariance of `α` and the left equivariance of `β`, both along `g`, are used:
  they identify the two middle actions);
* `Cattrace.Bimod.squareTensor α β hα hβ : (M.tensorBimod N).X ⟶ (M'.tensorBimod N').X`, the induced morphism of coequalizers
  (`colimMap` of the `parallelPairHom`; node step 3, part (i)); it is the `α ⊙ β` of the node;
* `π_squareTensor`: `coequalizer.π _ _ ≫ squareTensor α β hα hβ = (α ⊗ₘ β) ≫ coequalizer.π _ _`, and `squareTensor_unique`: it is the
  only morphism with this property (`coequalizer.hom_ext`);
* `squareTensor_actLeft` (over `f`) and `squareTensor_actRight` (over `h`): `α ⊙ β` is equivariant over `(f, h)` (node steps 4-5,
  part (ii)) — so it is again a square of `Mod(C)`;
* `squareTensor_whiskerRight_whiskerLeft`: for `f, g, h` identities and `α`, `β` bimodule maps, `α ⊙ β` is the underlying morphism of
  `Bimod.whiskerRight α N ≫ Bimod.whiskerLeft M' β`, the horizontal composite of 2-cells of `Bimod.monBicategory` (node step 6,
  part (iii)); so the double category built on this lemma has `Bimod.monBicategory` as its horizontal bicategory.

In Shulman's `Mod` (rings): `(α ⊙ β)(m ⊗ n) = α(m) ⊗ β(n)`, well defined on `M ⊗_B N → M' ⊗_{B'} N'` because
`α(m b) ⊗ β(n) = α(m) g(b) ⊗ β(n) = α(m) ⊗ g(b) β(n) = α(m) ⊗ β(b n)`.

## Conventions
Composition is diagrammatic (`f ≫ g` is `f` then `g`). The equivariance equations use the tensor of morphisms `f ⊗ₘ α`; for `f = 𝟙 _` it
is the whiskering `A.X ◁ α` of Mathlib's `Bimod.Hom.left_act_hom` (`id_tensorHom`). Stated over Mathlib's raw data only (`Mon C`,
`Bimod`, `tensorBimod`, the coequalizer); the square type of `Mod(C)` (`lem_mod_double_category_squares`) is not imported, so that
`def_mod_double_category` can refer to both without a cycle.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable {A A' B B' D D' : Mon C} {M : _root_.Bimod A B} {M' : _root_.Bimod A' B'} {N : _root_.Bimod B D} {N' : _root_.Bimod B' D'}

/-- Node step 1, the first square of the morphism of parallel pairs: `(M.actRight ▷ N.X) ≫ (α ⊗ₘ β) = ((α ⊗ₘ g) ⊗ₘ β) ≫ (M'.actRight ▷ N'.X)`,
by `tensorHom_def`, `comp_whiskerRight`, the right equivariance of `α` along `g` and `whisker_exchange`. -/
theorem squareTensor_sq₁ {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) :
    (M.actRight ▷ N.X) ≫ (α ⊗ₘ β) = ((α ⊗ₘ g) ⊗ₘ β) ≫ (M'.actRight ▷ N'.X) := by
  rw [tensorHom_def α β, ← Category.assoc, ← comp_whiskerRight, hα, comp_whiskerRight, Category.assoc,
    ← whisker_exchange, ← Category.assoc, ← tensorHom_def]

/-- Node step 2, the second square: `((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft)) ≫ (α ⊗ₘ β) = ((α ⊗ₘ g) ⊗ₘ β) ≫ ((α_ _ _ _).hom ≫ (M'.X ◁ N'.actLeft))`,
by `tensorHom_def'`, `whiskerLeft_comp`, the left equivariance of `β` along `g`, `whisker_exchange` and `associator_naturality`. -/
theorem squareTensor_sq₂ {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft) :
    ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ≫ (α ⊗ₘ β) =
      ((α ⊗ₘ g) ⊗ₘ β) ≫ ((α_ M'.X B'.X N'.X).hom ≫ (M'.X ◁ N'.actLeft)) := by
  rw [Category.assoc, tensorHom_def' α β, ← Category.assoc (M.X ◁ N.actLeft), ← whiskerLeft_comp, hβ,
    whiskerLeft_comp, Category.assoc, whisker_exchange, ← Category.assoc (M.X ◁ (g ⊗ₘ β)), ← tensorHom_def',
    ← Category.assoc, ← associator_naturality, Category.assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The horizontal composite `α ⊙ β` of two squares of `Mod(C)`** (node part (i)): for `α : M.X ⟶ M'.X` right-equivariant along `g` and
`β : N.X ⟶ N'.X` left-equivariant along `g`, the morphism of coequalizers `(M.tensorBimod N).X ⟶ (M'.tensorBimod N').X` induced by
`α ⊗ₘ β` (`colimMap` of the `parallelPairHom` whose squares are `squareTensor_sq₁`, `squareTensor_sq₂`). Its only property is
`π_squareTensor`; it is equivariant over `(f, h)` when `α` is over `(f, g)` and `β` over `(g, h)` (`squareTensor_actLeft`,
`squareTensor_actRight`), and in the globular case it is Mathlib's `whiskerRight α N ≫ whiskerLeft M' β`
(`squareTensor_whiskerRight_whiskerLeft`). Shulman, Example 2.4; `(α ⊙ β)(m ⊗ n) = α(m) ⊗ β(n)` in `Mod`. -/
noncomputable def squareTensor {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft) :
    (M.tensorBimod N).X ⟶ (M'.tensorBimod N').X :=
  colimMap (parallelPairHom _ _ _ _ ((α ⊗ₘ g) ⊗ₘ β) (α ⊗ₘ β) (squareTensor_sq₁ α β hα) (squareTensor_sq₂ α β hβ))

/-- The defining equation of `α ⊙ β` (node step 3): `π_{M,N} ≫ (α ⊙ β) = (α ⊗ₘ β) ≫ π_{M',N'}` (`ι_colimMap`, `parallelPairHom_app_one`). -/
@[reassoc (attr := simp)]
theorem π_squareTensor {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft) :
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ≫ squareTensor α β hα hβ =
      (α ⊗ₘ β) ≫ coequalizer.π (M'.actRight ▷ N'.X) ((α_ M'.X B'.X N'.X).hom ≫ (M'.X ◁ N'.actLeft)) := by
  unfold squareTensor
  erw [ι_colimMap, parallelPairHom_app_one]

/-- `α ⊙ β` is the unique morphism `(M.tensorBimod N).X ⟶ (M'.tensorBimod N').X` with `π ≫ k = (α ⊗ₘ β) ≫ π'` (node step 3: `π` is an
epimorphism, `coequalizer.hom_ext`). -/
theorem squareTensor_unique {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft)
    (k : (M.tensorBimod N).X ⟶ (M'.tensorBimod N').X)
    (hk : coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ≫ k =
      (α ⊗ₘ β) ≫ coequalizer.π (M'.actRight ▷ N'.X) ((α_ M'.X B'.X N'.X).hom ≫ (M'.X ◁ N'.actLeft))) :
    k = squareTensor α β hα hβ := by
  apply coequalizer.hom_ext
  rw [hk, π_squareTensor]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The square of the outer left actions (node step 4, the third equality): `(M.actLeft ▷ N.X) ≫ (α ⊗ₘ β) = ((f ⊗ₘ α) ⊗ₘ β) ≫ (M'.actLeft ▷ N'.X)`
for `α` left-equivariant along `f` — the shape of `squareTensor_sq₁` with the left action. -/
theorem squareTensor_actLeft_sq {f : A.X ⟶ A'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hαl : M.actLeft ≫ α = (f ⊗ₘ α) ≫ M'.actLeft) :
    (M.actLeft ▷ N.X) ≫ (α ⊗ₘ β) = ((f ⊗ₘ α) ⊗ₘ β) ≫ (M'.actLeft ▷ N'.X) := by
  rw [tensorHom_def α β, ← Category.assoc, ← comp_whiskerRight, hαl, comp_whiskerRight, Category.assoc,
    ← whisker_exchange, ← Category.assoc, ← tensorHom_def]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The square of the outer right actions (node step 5, the third equality): `(M.X ◁ N.actRight) ≫ (α ⊗ₘ β) = (α ⊗ₘ (β ⊗ₘ h)) ≫ (M'.X ◁ N'.actRight)`
for `β` right-equivariant along `h` — the shape of `squareTensor_sq₂` without the associator. -/
theorem squareTensor_actRight_sq {h : D.X ⟶ D'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hβr : N.actRight ≫ β = (β ⊗ₘ h) ≫ N'.actRight) :
    (M.X ◁ N.actRight) ≫ (α ⊗ₘ β) = (α ⊗ₘ (β ⊗ₘ h)) ≫ (M'.X ◁ N'.actRight) := by
  rw [tensorHom_def' α β, ← Category.assoc, ← whiskerLeft_comp, hβr, whiskerLeft_comp, Category.assoc,
    whisker_exchange, ← Category.assoc, ← tensorHom_def']

/-- **Left equivariance of `α ⊙ β` over `f`** (node step 4, part (ii)): `(M ⊙ N).actLeft ≫ (α ⊙ β) = (f ⊗ₘ (α ⊙ β)) ≫ (M' ⊙ N').actLeft`.
Proof: `tensorLeft A.X` preserves the coequalizer, so `A.X ◁ π` is an epimorphism (`map_π_epi`) and it suffices to compare after it;
the left side becomes `(α_ _ _ _).inv ≫ (M.actLeft ▷ N.X) ≫ (α ⊗ₘ β) ≫ π'` (`_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft`, `π_squareTensor`) and then
`(α_ _ _ _).inv ≫ ((f ⊗ₘ α) ⊗ₘ β) ≫ (M'.actLeft ▷ N'.X) ≫ π'` (`squareTensor_actLeft_sq`); the right side becomes
`(f ▷ _) ≫ (A'.X ◁ (α ⊗ₘ β)) ≫ (α_ _ _ _).inv ≫ (M'.actLeft ▷ N'.X) ≫ π'` (`tensorHom_def`, `whisker_exchange`, `π_squareTensor`,
`whiskerLeft_π_actLeft` for `M', N'`), which is the same by `tensorHom_def` and `associator_inv_naturality`. Mathlib's proof of the
`left_act_hom` field of `Bimod.whiskerLeft`/`whiskerRight` with `f` inserted. -/
theorem squareTensor_actLeft {f : A.X ⟶ A'.X} {g : B.X ⟶ B'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hαl : M.actLeft ≫ α = (f ⊗ₘ α) ≫ M'.actLeft)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft) :
    (M.tensorBimod N).actLeft ≫ squareTensor α β hα hβ =
      (f ⊗ₘ squareTensor α β hα hβ) ≫ (M'.tensorBimod N').actLeft := by
  refine (cancel_epi ((tensorLeft _).map (coequalizer.π _ _))).1 ?_
  dsimp
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft]
  slice_lhs 3 4 => rw [π_squareTensor]
  slice_lhs 2 3 => rw [squareTensor_actLeft_sq α β hαl]
  rw [tensorHom_def f (squareTensor α β hα hβ)]
  slice_rhs 1 2 => erw [whisker_exchange]
  slice_rhs 2 3 => rw [← whiskerLeft_comp, π_squareTensor, whiskerLeft_comp]
  slice_rhs 3 4 => rw [_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft]
  slice_rhs 1 2 => rw [← tensorHom_def]
  slice_rhs 1 2 => rw [associator_inv_naturality]
  simp only [Category.assoc]

/-- **Right equivariance of `α ⊙ β` over `h`** (node step 5, part (ii)): `(M ⊙ N).actRight ≫ (α ⊙ β) = ((α ⊙ β) ⊗ₘ h) ≫ (M' ⊙ N').actRight`.
Proof: the mirror of `squareTensor_actLeft` after the epimorphism `π ▷ D.X` (`tensorRight D.X` preserves the coequalizer): the left side
becomes `(α_ _ _ _).hom ≫ (M.X ◁ N.actRight) ≫ (α ⊗ₘ β) ≫ π'` (`TensorBimod.π_tensor_id_actRight`, `π_squareTensor`) and then
`(α_ _ _ _).hom ≫ (α ⊗ₘ (β ⊗ₘ h)) ≫ (M'.X ◁ N'.actRight) ≫ π'` (`squareTensor_actRight_sq`); the right side becomes
`(_ ◁ h) ≫ ((α ⊗ₘ β) ▷ D'.X) ≫ (α_ _ _ _).hom ≫ (M'.X ◁ N'.actRight) ≫ π'` (`tensorHom_def'`, `whisker_exchange`, `π_squareTensor`,
`π_tensor_id_actRight` for `M', N'`), the same by `tensorHom_def'` and `associator_naturality`. With `squareTensor_actLeft`, `α ⊙ β` is
equivariant over `(f, h)`: a square of `Mod(C)` again. -/
theorem squareTensor_actRight {g : B.X ⟶ B'.X} {h : D.X ⟶ D'.X} (α : M.X ⟶ M'.X) (β : N.X ⟶ N'.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g) ≫ M'.actRight) (hβ : N.actLeft ≫ β = (g ⊗ₘ β) ≫ N'.actLeft)
    (hβr : N.actRight ≫ β = (β ⊗ₘ h) ≫ N'.actRight) :
    (M.tensorBimod N).actRight ≫ squareTensor α β hα hβ =
      (squareTensor α β hα hβ ⊗ₘ h) ≫ (M'.tensorBimod N').actRight := by
  refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
  dsimp
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.π_tensor_id_actRight]
  slice_lhs 3 4 => rw [π_squareTensor]
  slice_lhs 2 3 => rw [squareTensor_actRight_sq α β hβr]
  rw [tensorHom_def' (squareTensor α β hα hβ) h]
  slice_rhs 1 2 => erw [← whisker_exchange]
  slice_rhs 2 3 => rw [← comp_whiskerRight, π_squareTensor, comp_whiskerRight]
  slice_rhs 3 4 => rw [_root_.Bimod.TensorBimod.π_tensor_id_actRight]
  slice_rhs 1 2 => rw [← tensorHom_def']
  slice_rhs 1 2 => rw [associator_naturality]
  simp only [Category.assoc]

/-- **The globular case** (node step 6, part (iii)): for `f, g, h` identities and `α : M ⟶ M'`, `β : N ⟶ N'` bimodule maps (Mathlib's `Bimod.Hom`;
their equivariance equations are `right_act_hom`/`left_act_hom` through `tensorHom_id`/`id_tensorHom`), `α ⊙ β` is the underlying morphism of
`Bimod.whiskerRight α N ≫ Bimod.whiskerLeft M' β`, the horizontal composite `α ▷ N ≫ M' ◁ β` of 2-cells of `Bimod.monBicategory`
(`Bimod.whiskerRight`, `Bimod.whiskerLeft` are `colimMap`s of `parallelPairHom`s whose target components are `α.hom ▷ N.X` and `M'.X ◁ β.hom`;
`π ≫ (…).hom = (α.hom ▷ N.X) ≫ (M'.X ◁ β.hom) ≫ π' = (α.hom ⊗ₘ β.hom) ≫ π'` by `ι_colimMap`, `parallelPairHom_app_one`, `tensorHom_def`; then
`squareTensor_unique`). Hence on globular squares `⊙` is the horizontal composition of `Bimod.monBicategory`, which is what makes it the
horizontal bicategory of the double category built on this lemma. -/
theorem squareTensor_whiskerRight_whiskerLeft {M M' : _root_.Bimod A B} {N N' : _root_.Bimod B D} (α : M ⟶ M') (β : N ⟶ N') :
    squareTensor (g := 𝟙 B.X) α.hom β.hom (by rw [tensorHom_id]; exact α.right_act_hom)
        (by rw [id_tensorHom]; exact β.left_act_hom) =
      (_root_.Bimod.whiskerRight α N ≫ _root_.Bimod.whiskerLeft M' β).hom := by
  symm
  apply squareTensor_unique
  rw [_root_.Bimod.comp_hom', ← Category.assoc, _root_.Bimod.whiskerRight_hom, _root_.Bimod.whiskerLeft_hom]
  erw [ι_colimMap, parallelPairHom_app_one, Category.assoc, ι_colimMap, parallelPairHom_app_one]
  rw [← Category.assoc, ← tensorHom_def]

end Cattrace.Bimod
