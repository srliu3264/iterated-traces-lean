import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The tensor product of two reflexive coequalizers is a coequalizer

DAG node `lem_bimod_tensor_of_reflexive_coequalizers` (G3 hand MS, 2026-11-12, in the split of
`lem_mod_double_category_symmetric_monoidal`; stated by G4). Source: the paper
(`literature/iterated_traces-src/iterated_traces.tex` lines 2345-2375) identifies
`(M ⊗ N) ⊙ (M' ⊗ N')` with `(M ⊙ M') ⊗ (N ⊙ N')` "at each level of the geometric realizations"
through the shuffle homomorphisms; Shulman (*Constructing symmetric monoidal bicategories*,
Example 2.10) calls the same identification for `Mod` "easily seen". This module states the one-level
(coequalizer) version that both leave unsaid: the monoidal-category form of the standard fact that
reflexive coequalizers commute with finite products (reflexive coequalizers are sifted colimits).

## Statement

Let `C` be a monoidal category in which `tensorLeft X = X ⊗ -` and `tensorRight X = - ⊗ X` preserve
coequalizers for every `X`, in the form Mathlib's `Bimod` assumes them
(`[∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]` and likewise `tensorRight`,
`Mathlib/CategoryTheory/Monoidal/Bimod.lean`), so that the user can apply the lemma in `Bimod`'s context
with the instances it already has. Let `(f₁, g₁ : X₁ ⇉ Y₁)` and `(f₂, g₂ : X₂ ⇉ Y₂)` be reflexive pairs
(Mathlib's `IsReflexivePair`: a common section `s_i` with `s_i ≫ f_i = 𝟙 = s_i ≫ g_i`), and let
`π₁ : Y₁ ⟶ Q₁`, `π₂ : Y₂ ⟶ Q₂` be coequalizers of them, given as colimit coforks
`IsColimit (Cofork.ofπ π_i w_i)`. Then `π₁ ⊗ₘ π₂ : Y₁ ⊗ Y₂ ⟶ Q₁ ⊗ Q₂` is a coequalizer of the tensored pair
`(f₁ ⊗ₘ f₂, g₁ ⊗ₘ g₂)`:

* `Cattrace.tensorHom_cofork_condition`: `π₁ ⊗ₘ π₂` coequalizes the tensored pair (no hypothesis);
* `Cattrace.existsUnique_desc_tensorHom_of_reflexive` (the content, proved): a morphism
  `h : Y₁ ⊗ Y₂ ⟶ Z` with `(f₁ ⊗ₘ f₂) ≫ h = (g₁ ⊗ₘ g₂) ≫ h` factors uniquely through `π₁ ⊗ₘ π₂`;
* `Cattrace.isColimitCoforkTensorOfReflexive`: `IsColimit (Cofork.ofπ (π₁ ⊗ₘ π₂) _)`, built from the
  previous theorem by `Cofork.IsColimit.ofExistsUnique` (the Prop theorem carries the mathematics, the
  definition only packages it, so the definition can never be hollow);
* `Cattrace.isColimitCoforkTensorCoequalizerOfReflexive`: the same for Mathlib's chosen coequalizers
  `coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂` (under `[HasCoequalizers C]`), and
  `Cattrace.tensorCoequalizerIso`: the canonical map
  `coequalizer (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ⟶ coequalizer f₁ g₁ ⊗ coequalizer f₂ g₂` induced by `π₁ ⊗ₘ π₂` is an
  isomorphism (`Cattrace.π_tensorCoequalizerIso_hom`).

**Why this form.** The user, the interchange isomorphism `x : (M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂) ≅ (M₁ ⊙ M₂) ⊠ (N₁ ⊙ N₂)`
of `lem_mod_double_category_symmetric_monoidal`, has `π_i = coequalizer.π f_i g_i` (the projection of
`TensorBimod.X`) and needs exactly "`π₁ ⊗ π₂` is a coequalizer of `(f₁ ⊗ f₂, g₁ ⊗ g₂)`": it builds `x⁻¹` as the
map induced on this coequalizer (`IsColimit.desc`) and proves `x ≫ x⁻¹ = 𝟙` by `Cofork.IsColimit.hom_ext`.
The colimit coforks are given as `IsColimit (Cofork.ofπ π w)`, the shape of Mathlib's
`coequalizerIsCoequalizer f g` and of `isColimitCoforkMapOfIsColimit`, so the user passes
`coequalizerIsCoequalizer` (or uses the specialization), and the result's cofork is literally
`Cofork.ofπ (π₁ ⊗ₘ π₂) _`, with `Cofork.π_ofπ` a `simp`/`rfl` lemma. The main statement does not need
`HasCoequalizers C` (it speaks of given colimit coforks); the node lists it among the standing hypotheses of
`Bimod`, and the two specializations carry it.

**Reflexivity cannot be dropped** (the node's counterexample): in `Ab` with `X₁ = Y₁ = X₂ = Y₂ = ℤ`,
`(f₁, g₁) = (1, 0)` has coequalizer `0` and `(f₂, g₂) = (0, 0)` has coequalizer `ℤ`, while
`(f₁ ⊗ f₂, g₁ ⊗ g₂) = (0, 0)` has coequalizer `ℤ ≠ 0 ⊗ ℤ = 0`. The pair `(1, 0)` has no common section.

## Proof (the node's seven steps; the Lean proof follows them)

Notation: `π₁₂ := π₁ ⊗ₘ π₂ = (Y₁ ◁ π₂) ≫ (π₁ ▷ Q₂)` (`tensorHom_def'`). The preservation instances give
`PreservesColimit (parallelPair f g) (tensorLeft X)` for every pair, hence (`isColimitCoforkMapOfIsColimit`)
that `X ◁ π_i` is again a colimit cofork projection, so an epimorphism (`epi_of_isColimit_cofork`); likewise
`tensorRight`.

1. `π₁₂` coequalizes the tensored pair: `(f₁ ⊗ₘ f₂) ≫ (π₁ ⊗ₘ π₂) = (f₁ ≫ π₁) ⊗ₘ (f₂ ≫ π₂) = (g₁ ≫ π₁) ⊗ₘ (g₂ ≫ π₂)
   = (g₁ ⊗ₘ g₂) ≫ (π₁ ⊗ₘ π₂)` (`tensorHom_comp_tensorHom`, the two conditions). This is
   `tensorHom_cofork_condition`.
2. Let `h : Y₁ ⊗ Y₂ ⟶ Z` with `(f₁ ⊗ₘ f₂) ≫ h = (g₁ ⊗ₘ g₂) ≫ h`. By reflexivity `h` coequalizes each pair
   separately: with `s₁ := commonSection f₁ g₁`, `Y₁ ◁ f₂ = (s₁ ▷ X₂) ≫ (f₁ ⊗ₘ f₂)` and
   `Y₁ ◁ g₂ = (s₁ ▷ X₂) ≫ (g₁ ⊗ₘ g₂)` (`tensorHom_comp_tensorHom`, `section_comp_left/right`, `id_tensorHom`),
   so `(Y₁ ◁ f₂) ≫ h = (s₁ ▷ X₂) ≫ (f₁ ⊗ₘ f₂) ≫ h = (s₁ ▷ X₂) ≫ (g₁ ⊗ₘ g₂) ≫ h = (Y₁ ◁ g₂) ≫ h`; with
   `X₁ ◁ s₂` likewise `(f₁ ▷ Y₂) ≫ h = (g₁ ▷ Y₂) ≫ h`. This is the only use of the common sections.
3. `tensorLeft Y₁` preserves the coequalizer of `(f₂, g₂)`, so `Y₁ ◁ π₂` is a coequalizer of
   `(Y₁ ◁ f₂, Y₁ ◁ g₂)` (`isColimitCoforkMapOfIsColimit (tensorLeft Y₁)`); hence `h = (Y₁ ◁ π₂) ≫ h'` for a
   unique `h' : Y₁ ⊗ Q₂ ⟶ Z` (`Cofork.IsColimit.desc`, `π_desc`; with Mathlib's chosen coequalizers this is
   `Bimod`'s `id_tensor_π_preserves_coequalizer_inv_desc`).
4. `h'` coequalizes `(f₁ ▷ Q₂, g₁ ▷ Q₂)`: `X₁ ◁ π₂` is an epimorphism (step 3 for `tensorLeft X₁`), and
   `(X₁ ◁ π₂) ≫ (f₁ ▷ Q₂) ≫ h' = (f₁ ▷ Y₂) ≫ (Y₁ ◁ π₂) ≫ h'` (`whisker_exchange`) `= (f₁ ▷ Y₂) ≫ h
   = (g₁ ▷ Y₂) ≫ h = (X₁ ◁ π₂) ≫ (g₁ ▷ Q₂) ≫ h'`; cancel the epimorphism.
5. `tensorRight Q₂` preserves the coequalizer of `(f₁, g₁)`, so `π₁ ▷ Q₂` is a coequalizer of
   `(f₁ ▷ Q₂, g₁ ▷ Q₂)`; hence `h' = (π₁ ▷ Q₂) ≫ h''` for a unique `h'' : Q₁ ⊗ Q₂ ⟶ Z`
   (`π_tensor_id_preserves_coequalizer_inv_desc` in `Bimod`'s form). Then
   `h = (Y₁ ◁ π₂) ≫ (π₁ ▷ Q₂) ≫ h'' = π₁₂ ≫ h''`: existence.
6. Uniqueness: `π₁₂ = (Y₁ ◁ π₂) ≫ (π₁ ▷ Q₂)` is a composite of two epimorphisms (each the projection of a
   preserved coequalizer), hence an epimorphism (`epi_comp`), so `h''` is unique.
7. Steps 1-6 are the universal property: `Cofork.ofπ π₁₂ _` is a colimit cofork
   (`Cofork.IsColimit.ofExistsUnique`), and the canonical map
   `coequalizer (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ⟶ Q₁ ⊗ Q₂` is an isomorphism (`IsColimit.coconePointUniqueUpToIso`).

## Mathlib (v4.35.0) searched

Mathlib has the one-variable facts only (`PreservesCoequalizer.iso`, `isColimitOfHasCoequalizerOfPreservesColimit`,
`Bimod.lean`'s `id_tensor_π_preserves_coequalizer_inv_desc`, `π_tensor_id_preserves_coequalizer_inv_desc`). The
general two-variable statement is `IsColimit.tensor` (`Mathlib/CategoryTheory/Monoidal/Limits/Colimits.lean`):
for `F₁ F₂ : J ⥤ C` with `[PreservesColimit₂ F₁ F₂ (curriedTensor C)]` and `[IsSifted J]`, the tensor of two
colimit cocones is a colimit cocone of `F₁ ⊗ F₂`; its `PreservesColimit₂` hypothesis follows from the one-variable
preservations (`PreservesColimit₂.of_preservesColimits_in_each_variable`). It does not apply here: the indexing
category of a reflexive pair, `WalkingReflexivePair` (`Mathlib/CategoryTheory/Limits/Shapes/Reflexive.lean`,
with `reflexiveCoequalizerIsoCoequalizer`), has no `IsSifted` instance in Mathlib v4.35.0 (the instances are
filtered categories, categories with binary coproducts, and products of sifted categories;
`grep IsSifted` over Mathlib, 2026-11-12), and `WalkingParallelPair` is not sifted (it is not even connected
in the needed sense: the counterexample above). Proving `IsSifted WalkingReflexivePair` and transporting along
`reflexiveCoequalizerIsoCoequalizer` is the node's route (b), longer than the direct proof above.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Condition

variable {X₁ Y₁ Q₁ X₂ Y₂ Q₂ : C} {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}

/-- The tensor product of two coequalizing morphisms coequalizes the tensored pair: if `f₁ ≫ π₁ = g₁ ≫ π₁`
and `f₂ ≫ π₂ = g₂ ≫ π₂`, then `(f₁ ⊗ₘ f₂) ≫ (π₁ ⊗ₘ π₂) = (g₁ ⊗ₘ g₂) ≫ (π₁ ⊗ₘ π₂)` (step 1 of the node
`lem_bimod_tensor_of_reflexive_coequalizers`; the functoriality of `⊗`, `tensorHom_comp_tensorHom`). It
is the condition of the cofork `Cofork.ofπ (π₁ ⊗ₘ π₂) _` whose colimit property the node states. -/
@[reassoc]
theorem tensorHom_cofork_condition {π₁ : Y₁ ⟶ Q₁} (w₁ : f₁ ≫ π₁ = g₁ ≫ π₁) {π₂ : Y₂ ⟶ Q₂}
    (w₂ : f₂ ≫ π₂ = g₂ ≫ π₂) :
    (f₁ ⊗ₘ f₂) ≫ (π₁ ⊗ₘ π₂) = (g₁ ⊗ₘ g₂) ≫ (π₁ ⊗ₘ π₂) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₁, w₂]

end Condition

section Reflexive

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {X₁ Y₁ Q₁ X₂ Y₂ Q₂ : C} {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
  [IsReflexivePair f₁ g₁] [IsReflexivePair f₂ g₂]

/-- **The tensor product of two reflexive coequalizers is a coequalizer** (DAG node
`lem_bimod_tensor_of_reflexive_coequalizers`, in its universal-property form). In a monoidal category `C`
whose `tensorLeft X` and `tensorRight X` preserve coequalizers for every `X` (as `Bimod` assumes), let
`(f₁, g₁)` and `(f₂, g₂)` be reflexive pairs with coequalizers `π₁ : Y₁ ⟶ Q₁`, `π₂ : Y₂ ⟶ Q₂` (colimit coforks
`h₁`, `h₂`). Then every `h : Y₁ ⊗ Y₂ ⟶ Z` with `(f₁ ⊗ₘ f₂) ≫ h = (g₁ ⊗ₘ g₂) ≫ h` factors through `π₁ ⊗ₘ π₂`
by a unique `k : Q₁ ⊗ Q₂ ⟶ Z`.

Proof (steps 2-6 of the node; the module docstring has them in full). Reflexivity makes `h` coequalize each
pair separately: `Y₁ ◁ f₂ = (commonSection f₁ g₁ ▷ X₂) ≫ (f₁ ⊗ₘ f₂)` and likewise for `g₂`, so
`(Y₁ ◁ f₂) ≫ h = (Y₁ ◁ g₂) ≫ h`; symmetrically `(f₁ ▷ Y₂) ≫ h = (g₁ ▷ Y₂) ≫ h`. Since `tensorLeft Y₁` preserves the
coequalizer of `(f₂, g₂)`, `h = (Y₁ ◁ π₂) ≫ h'` for a unique `h'` (`isColimitCoforkMapOfIsColimit`,
`Cofork.IsColimit.desc`). `h'` coequalizes `(f₁ ▷ Q₂, g₁ ▷ Q₂)`: precompose with the epimorphism `X₁ ◁ π₂`
(`tensorLeft X₁` preserves the coequalizer, `epi_of_isColimit_cofork`) and use `whisker_exchange` and the
previous equation. Since `tensorRight Q₂` preserves the coequalizer of `(f₁, g₁)`, `h' = (π₁ ▷ Q₂) ≫ k` for a
unique `k`, and `h = (Y₁ ◁ π₂) ≫ (π₁ ▷ Q₂) ≫ k = (π₁ ⊗ₘ π₂) ≫ k` (`tensorHom_def'`). Uniqueness: `π₁ ⊗ₘ π₂` is
the composite of the two epimorphisms `Y₁ ◁ π₂` and `π₁ ▷ Q₂` (`epi_comp`). Reflexivity cannot be dropped
(the counterexample in the module docstring). -/
theorem existsUnique_desc_tensorHom_of_reflexive {π₁ : Y₁ ⟶ Q₁} {w₁ : f₁ ≫ π₁ = g₁ ≫ π₁}
    {π₂ : Y₂ ⟶ Q₂} {w₂ : f₂ ≫ π₂ = g₂ ≫ π₂}
    (h₁ : IsColimit (Cofork.ofπ π₁ w₁)) (h₂ : IsColimit (Cofork.ofπ π₂ w₂))
    {Z : C} (h : Y₁ ⊗ Y₂ ⟶ Z) (wh : (f₁ ⊗ₘ f₂) ≫ h = (g₁ ⊗ₘ g₂) ≫ h) :
    ∃! k : Q₁ ⊗ Q₂ ⟶ Z, (π₁ ⊗ₘ π₂) ≫ k = h := by
  -- step 2: by reflexivity, `h` coequalizes each pair separately (the only use of the sections)
  have wL : (Y₁ ◁ f₂) ≫ h = (Y₁ ◁ g₂) ≫ h := by
    have e : ∀ (u : X₂ ⟶ Y₂) (v : X₁ ⟶ Y₁), commonSection f₁ g₁ ≫ v = 𝟙 Y₁ →
        Y₁ ◁ u = (commonSection f₁ g₁ ▷ X₂) ≫ (v ⊗ₘ u) := fun u v hv => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, hv, Category.id_comp, id_tensorHom]
    rw [e f₂ f₁ (section_comp_left f₁ g₁), e g₂ g₁ (section_comp_right f₁ g₁), Category.assoc,
      Category.assoc, wh]
  have wR : (f₁ ▷ Y₂) ≫ h = (g₁ ▷ Y₂) ≫ h := by
    have e : ∀ (v : X₁ ⟶ Y₁) (u : X₂ ⟶ Y₂), commonSection f₂ g₂ ≫ u = 𝟙 Y₂ →
        v ▷ Y₂ = (X₁ ◁ commonSection f₂ g₂) ≫ (v ⊗ₘ u) := fun v u hu => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, hu, Category.id_comp, tensorHom_id]
    rw [e f₁ f₂ (section_comp_left f₂ g₂), e g₁ g₂ (section_comp_right f₂ g₂), Category.assoc,
      Category.assoc, wh]
  -- steps 3 and 5: the whiskered projections are coequalizers of the whiskered pairs
  -- (`tensorLeft Y₁`, `tensorLeft X₁`, `tensorRight Q₂` preserve coequalizers), hence epimorphisms
  have hL : IsColimit (Cofork.ofπ (Y₁ ◁ π₂) (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, w₂]) :
      Cofork (Y₁ ◁ f₂) (Y₁ ◁ g₂)) :=
    isColimitCoforkMapOfIsColimit (tensorLeft Y₁) w₂ h₂
  have hX : IsColimit (Cofork.ofπ (X₁ ◁ π₂) (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, w₂]) :
      Cofork (X₁ ◁ f₂) (X₁ ◁ g₂)) :=
    isColimitCoforkMapOfIsColimit (tensorLeft X₁) w₂ h₂
  have hR : IsColimit (Cofork.ofπ (π₁ ▷ Q₂) (by rw [← comp_whiskerRight, ← comp_whiskerRight, w₁]) :
      Cofork (f₁ ▷ Q₂) (g₁ ▷ Q₂)) :=
    isColimitCoforkMapOfIsColimit (tensorRight Q₂) w₁ h₁
  have : Epi (Y₁ ◁ π₂) := epi_of_isColimit_cofork hL
  have : Epi (X₁ ◁ π₂) := epi_of_isColimit_cofork hX
  have : Epi (π₁ ▷ Q₂) := epi_of_isColimit_cofork hR
  -- step 3: `h = (Y₁ ◁ π₂) ≫ h'`
  obtain ⟨h', fac1⟩ := Cofork.IsColimit.desc' hL h wL
  replace fac1 : (Y₁ ◁ π₂) ≫ h' = h := fac1
  -- step 4: `h'` coequalizes `(f₁ ▷ Q₂, g₁ ▷ Q₂)`, after the epimorphism `X₁ ◁ π₂`
  have wR' : (f₁ ▷ Q₂) ≫ h' = (g₁ ▷ Q₂) ≫ h' := by
    have e : ∀ u : X₁ ⟶ Y₁, (X₁ ◁ π₂) ≫ (u ▷ Q₂) ≫ h' = (u ▷ Y₂) ≫ h := fun u => by
      rw [← Category.assoc, whisker_exchange, Category.assoc, fac1]
    rw [← cancel_epi (X₁ ◁ π₂), e f₁, e g₁, wR]
  -- step 5: `h' = (π₁ ▷ Q₂) ≫ k`, so `h = (π₁ ⊗ₘ π₂) ≫ k`
  obtain ⟨k, fac2⟩ := Cofork.IsColimit.desc' hR h' wR'
  replace fac2 : (π₁ ▷ Q₂) ≫ k = h' := fac2
  have fac : (π₁ ⊗ₘ π₂) ≫ k = h := by
    rw [tensorHom_def', Category.assoc, fac2, fac1]
  refine ⟨k, fac, fun m hm => ?_⟩
  -- step 6: uniqueness, `π₁ ⊗ₘ π₂ = (Y₁ ◁ π₂) ≫ (π₁ ▷ Q₂)` being an epimorphism
  have : Epi (π₁ ⊗ₘ π₂) := by
    rw [tensorHom_def']
    infer_instance
  rw [← cancel_epi (π₁ ⊗ₘ π₂), hm, fac]

/-- **The tensor product of two reflexive coequalizers is a coequalizer** (DAG node
`lem_bimod_tensor_of_reflexive_coequalizers`). In a monoidal category `C` whose `tensorLeft X` and
`tensorRight X` preserve coequalizers for every `X` (the hypotheses of Mathlib's `Bimod`), for reflexive pairs
`(f₁, g₁ : X₁ ⇉ Y₁)`, `(f₂, g₂ : X₂ ⇉ Y₂)` with coequalizers `π₁ : Y₁ ⟶ Q₁`, `π₂ : Y₂ ⟶ Q₂` (given as colimit
coforks `IsColimit (Cofork.ofπ π_i w_i)`, the form of `coequalizerIsCoequalizer`), the cofork
`Cofork.ofπ (π₁ ⊗ₘ π₂) _` of the tensored pair `(f₁ ⊗ₘ f₂, g₁ ⊗ₘ g₂)` is a colimit: `π₁ ⊗ₘ π₂` is a coequalizer of
`(f₁ ⊗ₘ f₂, g₁ ⊗ₘ g₂)`. Built from `existsUnique_desc_tensorHom_of_reflexive`, which carries the proof. -/
noncomputable def isColimitCoforkTensorOfReflexive {π₁ : Y₁ ⟶ Q₁} {w₁ : f₁ ≫ π₁ = g₁ ≫ π₁}
    {π₂ : Y₂ ⟶ Q₂} {w₂ : f₂ ≫ π₂ = g₂ ≫ π₂}
    (h₁ : IsColimit (Cofork.ofπ π₁ w₁)) (h₂ : IsColimit (Cofork.ofπ π₂ w₂)) :
    IsColimit (Cofork.ofπ (π₁ ⊗ₘ π₂) (tensorHom_cofork_condition w₁ w₂)) :=
  Cofork.IsColimit.ofExistsUnique fun s =>
    existsUnique_desc_tensorHom_of_reflexive h₁ h₂ s.π s.condition

section HasCoequalizers

variable [HasCoequalizers C] (f₁ g₁ f₂ g₂)

/-- `isColimitCoforkTensorOfReflexive` for Mathlib's chosen coequalizers: `coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂`
is a coequalizer of `(f₁ ⊗ₘ f₂, g₁ ⊗ₘ g₂)` when both pairs are reflexive and `⊗` preserves coequalizers in each
variable. This is the form the interchange isomorphism of `lem_mod_double_category_symmetric_monoidal`
uses, with `π_i` the projections of `TensorBimod.X`. -/
noncomputable def isColimitCoforkTensorCoequalizerOfReflexive :
    IsColimit (Cofork.ofπ (coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂)
      (tensorHom_cofork_condition (coequalizer.condition f₁ g₁) (coequalizer.condition f₂ g₂))) :=
  isColimitCoforkTensorOfReflexive (coequalizerIsCoequalizer f₁ g₁) (coequalizerIsCoequalizer f₂ g₂)

/-- The node's equivalent form: the canonical morphism `coequalizer (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ⟶ coequalizer f₁ g₁ ⊗
coequalizer f₂ g₂` induced by `coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂` is an isomorphism, for reflexive pairs
in a monoidal category whose `⊗` preserves coequalizers in each variable. Its `hom` is `coequalizer.desc
(coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂) _` (`π_tensorCoequalizerIso_hom`). -/
noncomputable def tensorCoequalizerIso :
    coequalizer (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ≅ coequalizer f₁ g₁ ⊗ coequalizer f₂ g₂ :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimitCoforkTensorCoequalizerOfReflexive f₁ g₁ f₂ g₂)

/-- `tensorCoequalizerIso` is the map induced by `coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂`. -/
@[reassoc (attr := simp)]
theorem π_tensorCoequalizerIso_hom :
    coequalizer.π (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ≫ (tensorCoequalizerIso f₁ g₁ f₂ g₂).hom =
      coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _ WalkingParallelPair.one

/-- The inverse of `tensorCoequalizerIso` is the map induced on the coequalizer `π₁ ⊗ₘ π₂` by the projection
`coequalizer.π (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)`. -/
@[reassoc (attr := simp)]
theorem tensorHom_π_tensorCoequalizerIso_inv :
    (coequalizer.π f₁ g₁ ⊗ₘ coequalizer.π f₂ g₂) ≫ (tensorCoequalizerIso f₁ g₁ f₂ g₂).inv =
      coequalizer.π (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
    (isColimitCoforkTensorCoequalizerOfReflexive f₁ g₁ f₂ g₂) WalkingParallelPair.one

end HasCoequalizers

end Reflexive

end Cattrace
