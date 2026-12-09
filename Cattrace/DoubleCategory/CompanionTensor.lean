import Cattrace.DoubleCategory.CompanionMap
import Cattrace.DoubleCategory.ProdCompanion
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.MonoidalPseudomonoid

/-!
# Tensors of companions (Shulman's Lemma 3.17)

DAG node `shulman_symmetric_3_17`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.17
(`thm:comp-ten`, lines 984-993): "Suppose that `D` is a monoidal double category and that
`f : A → B` and `g : C → D` have companions `f̂` and `ĝ` respectively. Then `f̂ ⊗ ĝ` is a companion of
`f ⊗ g`. — This follows from Lemma 3.16, since `⊗ : D × D → D` is a functor, and a companion in
`D × D` is simply a pair of companions in `D`." The two squares, written out in his commented-out
direct proof (lines 994-1005): `ε = (ε_f ⊗ ε_g)` then `u⁻¹ : f̂ ⊗ ĝ → U_B ⊗ U_D → U_{B ⊗ D}` and
`η = u` then `(η_f ⊗ η_g) : U_{A ⊗ C} → U_A ⊗ U_C → f̂ ⊗ ĝ`. (Shulman's `D` for the target of `g` is
`E` here, `D` being the double category.)

## The definition, exactly as the node's proof

The node's three steps are three landed modules, and the definition is their composite:

1. `⊗ : D × D → D` is a double functor with `F_U = u`, `F_⊙ = x`: `MonoidalDoubleCategory.tensorFunctor D₀`
   (`Cattrace.DoubleCategory.MonoidalPseudomonoid`, node `lem_monoidal_double_category_pseudomonoid` (a)),
   with `tensorFunctor_map f = f.1 ⊗ₘ f.2`, `tensorFunctor_mapSq α = tensorSq α.1 α.2`,
   `tensorFunctor_mapUnit A = unitInterchange A.1 A.2`, all `rfl`.
2. A pair of companions is a companion in `D × D`: `Companion.prod c d`
   (`Cattrace.DoubleCategory.ProdCompanion`, node `lem_double_category_prod_companion`; Shulman
   lines 991-992).
3. Lemma 3.16, the transport of a companion along a double functor: `Companion.map F c`
   (`Cattrace.DoubleCategory.CompanionMap`, node `shulman_symmetric_3_16`), with squares
   `mapEps = F(ε)` then `F_U⁻¹` and `mapEta = F_U` then `F(η)`.

So **`Companion.tensor c d := (c.prod d).map (tensorFunctor D₀)`**, a companion of `f ⊗ₘ g`, and the
squares of the statement are `rfl`: `tensor_hat`, `tensor_ε`, `tensor_η` (the boundary witnesses of
`vcomp` and `tensorSq` agree by proof irrelevance). The definition is deliberately the transport and
not a structure built from the squares: `shulman_symmetric_3_19` (`θ_{f̂,f̂'} ⊗ θ_{ĝ,ĝ'} = θ_{f̂⊗ĝ,f̂'⊗ĝ'}`)
applies `Companion.map_theta (tensorFunctor D₀) (c.prod d) (c'.prod d')` and needs the identification of
the transported structure with this one to be definitional (`tensor_eq_map`, `rfl`); and
`lem_companion_transport_functorial` (e), `shulman_symmetric_4_9` (a), `shulman_symmetric_4_10` and
`lem_theta_tensorator` read "the tensor companion structure" as exactly `⊗_*(f̂, ĝ)`.

The special cases of the node's last sentence: `Companion.unitTensor A d = (Companion.unit A).tensor d`
makes `U_A ⊗ ĝ` a companion of `𝟙 A ⊗ₘ g` (Lemma 3.12's structure on `U_A`,
`Cattrace.DoubleCategory.CompanionUnit`), `Companion.tensorUnit c C` makes `f̂ ⊗ U_C` a companion of
`f ⊗ₘ 𝟙 C`; the structure "3.17(3.12, 3.12)" on `U_A ⊗ U_C` that `lem_theta_tensorator` compares with
Lemma 3.12's structure on `U_{A ⊗ C}` is `(Companion.unit A).tensor (Companion.unit C)`. The conjoint twin
(Lemma 3.17 in `D^{h·op}`, Definition 3.1 lines 598-602) is `Conjoint.tensor`, from `Conjoint.prod` and
`Conjoint.map`.

Mathlib (v4.35.0) has no double categories and no companions (the searches recorded in
`def_companion`, `def_double_category`); nothing here is in Mathlib.

Conventions are those of `Basic`, `Companion`, `Monoidal`: `M ⊗ₕ N` the tensor of horizontal 1-cells,
`tensorSq α β hf hg` the tensor of squares over the boundary named by `hf`, `hg`,
`unitInterchange A C = u : U_{A ⊗ C} ≅ U_A ⊗ U_C`, `vcomp α β hf hg` "`α` then `β`".
-/

universe w v' v u

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

namespace Companion

variable {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E}

/-- **Shulman's Lemma 3.17** (`thm:comp-ten`, lines 984-993; node `shulman_symmetric_3_17`): the
tensor `f̂ ⊗ ĝ` of companions `f̂` of `f : A ⟶ B` and `ĝ` of `g : C ⟶ E` is a companion of `f ⊗ₘ g`,
with the squares `(ε_f ⊗ ε_g)` then `u⁻¹` and `u` then `(η_f ⊗ η_g)` (`tensor_ε`, `tensor_η`). It is
the companion structure of Lemma 3.16 (`Companion.map`) transported along the double functor
`⊗ : D × D → D` (`tensorFunctor D₀`, whose `F_U` is `u`) from the pair companion `(f̂, ĝ)` of `(f, g)`
in `D × D` (`Companion.prod`), exactly as Shulman's proof says — so that the identification is
definitional for `shulman_symmetric_3_19` (`tensor_eq_map`). -/
def tensor (c : Companion f) (d : Companion g) : Companion (f ⊗ₘ g) :=
  (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (tensorFunctor D₀)

/-- The tensor companion structure is the Lemma 3.16 transport along `⊗` of the pair companion, by
definition. -/
theorem tensor_eq_map (c : Companion f) (d : Companion g) :
    c.tensor d = (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (tensorFunctor D₀) :=
  rfl

/-- The 1-cell of `f̂ ⊗ ĝ` is `f̂ ⊗ₕ ĝ : A ⊗ C ⇸ B ⊗ E`. -/
@[simp] theorem tensor_hat (c : Companion f) (d : Companion g) :
    (c.tensor d).hat = c.hat ⊗ₕ d.hat :=
  rfl

/-- `ε` of `f̂ ⊗ ĝ` is `(ε_f ⊗ ε_g)` then `u⁻¹ : f̂ ⊗ ĝ → U_B ⊗ U_E → U_{B ⊗ E}`, over `(f ⊗ₘ g, 𝟙 (B ⊗ E))`
(Shulman's first commented diagram, lines 996-1000). -/
@[simp] theorem tensor_ε (c : Companion f) (d : Companion g) :
    (c.tensor d).ε =
      vcomp (tensorSq c.ε d.ε rfl (MonoidalCategory.id_tensorHom_id B E)) (unitInterchange B E).inv
        (Category.comp_id _) (Category.id_comp _) :=
  rfl

/-- `η` of `f̂ ⊗ ĝ` is `u` then `(η_f ⊗ η_g) : U_{A ⊗ C} → U_A ⊗ U_C → f̂ ⊗ ĝ`, over `(𝟙 (A ⊗ C), f ⊗ₘ g)`
(Shulman's second commented diagram, lines 1001-1005). -/
@[simp] theorem tensor_η (c : Companion f) (d : Companion g) :
    (c.tensor d).η =
      vcomp (unitInterchange A C).hom (tensorSq c.η d.η (MonoidalCategory.id_tensorHom_id A C) rfl)
        (Category.id_comp _) (Category.id_comp _) :=
  rfl

/-- The node's last sentence, first half: with Lemma 3.12's canonical companion `U_A` of `1_A`
(`Companion.unit A`), `U_A ⊗ ĝ` is a companion of `𝟙 A ⊗ₘ g`, with squares `(1_{U_A} ⊗ ε_g)` then `u⁻¹`
and `u` then `(1_{U_A} ⊗ η_g)` (the structure Stay's `A ⊗ Γ` cells live between,
`lem_theta_tensorator`, `shulman_symmetric_3_19`). -/
abbrev unitTensor (A : D₀) (d : Companion g) : Companion (𝟙 A ⊗ₘ g) :=
  (Companion.unit A).tensor d

/-- The node's last sentence, second half: `f̂ ⊗ U_C` is a companion of `f ⊗ₘ 𝟙 C`. -/
abbrev tensorUnit (c : Companion f) (C : D₀) : Companion (f ⊗ₘ 𝟙 C) :=
  c.tensor (Companion.unit C)

@[simp] theorem unitTensor_hat (A : D₀) (d : Companion g) :
    (unitTensor A d).hat = DoubleCategoryStruct.unit A ⊗ₕ d.hat :=
  rfl

@[simp] theorem tensorUnit_hat (c : Companion f) (C : D₀) :
    (tensorUnit c C).hat = c.hat ⊗ₕ DoubleCategoryStruct.unit C :=
  rfl

end Companion

namespace Conjoint

variable {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E}

/-- **Lemma 3.17 for conjoints** (Definition 3.1, lines 598-602: a conjoint is a companion in
`D^{h·op}`, and `⊗` is a double functor there too): the tensor `f̌ ⊗ ǧ` of conjoints is a conjoint of
`f ⊗ₘ g`, the transport (`Conjoint.map`) along `tensorFunctor D₀` of the pair conjoint
(`Conjoint.prod`), with squares `(ε'_f ⊗ ε'_g)` then `u⁻¹` and `u` then `(η'_f ⊗ η'_g)`. -/
def tensor (c : Conjoint f) (d : Conjoint g) : Conjoint (f ⊗ₘ g) :=
  (Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (tensorFunctor D₀)

/-- The tensor conjoint structure is the transport along `⊗` of the pair conjoint, by definition. -/
theorem tensor_eq_map (c : Conjoint f) (d : Conjoint g) :
    c.tensor d = (Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (tensorFunctor D₀) :=
  rfl

/-- The 1-cell of `f̌ ⊗ ǧ` is `f̌ ⊗ₕ ǧ : B ⊗ E ⇸ A ⊗ C`. -/
@[simp] theorem tensor_check (c : Conjoint f) (d : Conjoint g) :
    (c.tensor d).check = c.check ⊗ₕ d.check :=
  rfl

/-- `ε'` of `f̌ ⊗ ǧ` is `(ε'_f ⊗ ε'_g)` then `u⁻¹`, over `(𝟙 (B ⊗ E), f ⊗ₘ g)`. -/
@[simp] theorem tensor_ε' (c : Conjoint f) (d : Conjoint g) :
    (c.tensor d).ε' =
      vcomp (tensorSq c.ε' d.ε' (MonoidalCategory.id_tensorHom_id B E) rfl) (unitInterchange B E).inv
        (Category.id_comp _) (Category.comp_id _) :=
  rfl

/-- `η'` of `f̌ ⊗ ǧ` is `u` then `(η'_f ⊗ η'_g)`, over `(f ⊗ₘ g, 𝟙 (A ⊗ C))`. -/
@[simp] theorem tensor_η' (c : Conjoint f) (d : Conjoint g) :
    (c.tensor d).η' =
      vcomp (unitInterchange A C).hom (tensorSq c.η' d.η' rfl (MonoidalCategory.id_tensorHom_id A C))
        (Category.id_comp _) (Category.id_comp _) :=
  rfl

end Conjoint

end Cattrace.DoubleCategory
