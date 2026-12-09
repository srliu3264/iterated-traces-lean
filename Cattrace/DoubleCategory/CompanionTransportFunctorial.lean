import Cattrace.DoubleCategory.CompanionMap
import Cattrace.DoubleCategory.ProdCompanion
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.FunctorConstructions
import Cattrace.DoubleCategory.FunctorConstructionsAxioms
import Cattrace.DoubleCategory.MonoidalPseudomonoid
import Cattrace.DoubleCategory.CompanionTensor

/-!
# The transported companion structure is functorial in the double functor

DAG node `lem_companion_transport_functorial`. Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.16
(`thm:comp-func`, lines 963-982) transports a companion `(f̂, ε, η)` of `f : A → B` along a double
functor `F : D → E` to the companion `F_*(f̂, ε, η) := (F(f̂), F(ε)` then `F_U⁻¹, F_U` then `F(η))` of
`F f` (`Cattrace.DoubleCategory.CompanionMap`, `Companion.map F c`). The statement here is not in the
source: it is the step the proof of Theorem 5.1 (lines 1727-1736, "every 2-cell in these diagrams is a
θ isomorphism relating two companions of the same vertical isomorphism") leaves implicit when it reads
the Lemma 3.16 structures on `(⊗ ∘ (⊗ × 1))(f̂)`, `(⊗ ∘ (c_I, 1))(f̂)`, `(⊗ ∘ τ)(f̂)`, … as the syntactic
ones (Lemma 3.17 at each `⊗`, Lemma 3.12 at each `U_I`, the given structure at each letter). The
constructions of double functors are those of `def_double_functor_constructions` /
`lem_double_functor_constructions_axioms` (`DoubleFunctor.id`, `comp`, `pair`, `fst`, `snd`, `prod`,
`twist`, `const`, `bang`, `ofObj`); composition in `Dbl` is componentwise with `(G ∘ F)_U = G_U` then
`G(F_U)` (line 346).

Every clause is an **equality of companion structures** (1-cell and both squares; `Companion.ext`,
stated here): the two sides always have the same type on the nose, because the constructions act on
vertical 1-morphisms definitionally (`(G ∘ F) f = G (F f)`, `(F, F') f = (F f, F' f)`, `π₁ (f, f') = f`,
`c_I f = 𝟙 I`, `⊗ (f, g) = f ⊗ₘ g`), so no `Companion.cast` is needed anywhere.

* (a) `Companion.map_id`: `(1_D)_*(f̂, ε, η) = (f̂, ε, η)` — identity constraints, `ε then 1 = ε`.
* (b) `Companion.map_comp`: `(G ∘ F)_* = G_* ∘ F_*` — `G` is a functor on squares
  (`DoubleFunctor.mapSq_vcomp'`), the inverse of `G_U then G(F_U)` is `G(F_U)⁻¹ then G_U⁻¹`
  (`GlobularIso.trans_inv`), and vertical composition reassociates (`vcomp_gcomp`, `gcomp_vcomp`).
  The boundary bookkeeping of `G(F(α))` at a non-literal boundary is `DoubleFunctor.mapSq_mapSq`.
* (c) `Companion.map_pair` (`rfl`: everything in `E × E'` is componentwise), `map_fst`, `map_snd`
  (identity constraints), hence `map_prod` for `F × F' = (F ∘ π₁, F' ∘ π₂)` and `map_twist` for
  `τ = (π₂, π₁)`.
* (d) `Companion.map_const`: `(c_I)_*(f̂, ε, η) = (U_I, 1_{U_I}, 1_{U_I})`, Lemma 3.12's structure
  `Companion.unit I`; and the reading `c_I = I ∘ !` of `lem_double_functor_constructions_axioms` (d):
  `map_bang` (every companion goes to the unique one of the terminal double category) and
  `map_bang_comp_ofObj`.
* (e) `Companion.map_tensorFunctor`: for a monoidal double category and any companion `d` of
  `g : P → Q` in `D × D`, `⊗_*(d) = d.fst ⊗ d.snd`, Lemma 3.17's structure on the pair of its components
  (`rfl`, since `Companion.tensor` *is* the transport along `⊗` of the pair, `Companion.tensor_eq_map`
  in `CompanionTensor`, and `d = (d.fst, d.snd)`). For a pair `(f̂, ĝ)` this is `tensor_eq_map` itself,
  which is not restated.
* (f) The consequence the users need (`shulman_symmetric_4_10`, `shulman_symmetric_5_1`): for a
  composite `⊗ ∘ (F, G)` of `MonoidalDoubleCategory.tensorObj`, `(⊗ ∘ (F, G))_*(f̂) = F_*(f̂) ⊗ G_*(f̂)`
  (`map_tensorObj`, by (b), (c), (e)), and at the six endpoint functors of
  `lem_monoidal_double_category_pseudomonoid`: `map_tensorLeftAssoc` (`⊗ ∘ (⊗ × 1)`: `(f̂₁ ⊗ f̂₂) ⊗ f̂₃`
  with 3.17 twice), `map_tensorRightAssoc`, `map_tensorUnitLeft` (`U_I ⊗ f̂` with 3.12 at `U_I`,
  `Companion.unitTensor`), `map_tensorUnitRight`, `map_tensorSwap` (`⊗ ∘ τ`: `ĝ ⊗ f̂`), and the
  identity, (a); the projections `π₁, π₂, π₃` of `D × (D × D)` are `map_proj₁`, `map_proj₂`,
  `map_proj₃`. A general induction over expressions in `⊗`, `1`, `c_I`, pairings and projections
  is not formalized: the six instances are what the users apply.

**Conjoint twins** (added 2026-11-12 at G2's request for `shulman_symmetric_4_10` step 13, the dual for
conjoints invoked by `lem_theta_conjoint_cells` (3)): a conjoint is a companion in `D^{h·op}` (Definition
3.1, lines 598-602) and `Conjoint.map` is Lemma 3.16 read there, so every clause holds for conjoints with
`ε'`, `η'` in place of `ε`, `η` and the same proofs: `Conjoint.ext`, `Conjoint.map_id`, `map_comp`,
`map_pair`, `map_fst`, `map_snd`, `map_prod`, `map_twist`, `map_const`, `map_bang`, `map_bang_comp_ofObj`,
`map_proj₁/₂/₃`, `map_tensorFunctor` (`Conjoint.tensor`), `map_tensorObj`, `map_tensorLeftAssoc`,
`map_tensorRightAssoc`, `map_tensorUnitLeft`, `map_tensorUnitRight` (right-hand sides
`(Conjoint.unit I).tensor c` and `c.tensor (Conjoint.unit I)`, the library having no `Conjoint.unitTensor`),
`map_tensorSwap`.

Mathlib (v4.35.0) has no double categories (`def_double_category`); the bicategorical shadow of (b)
is `Pseudofunctor.comp_mapComp`, of Lemma 3.16 `Pseudofunctor.mapAdjunction`, for which no
functoriality lemma exists either (searches recorded in the node).

## Conventions

Those of `Cattrace.DoubleCategory.Basic`, `Functor`, `Companion`, `CompanionMap`: `vcomp α β hf hg` is
"`α` then `β`" over the boundary named by the proofs `hf`, `hg`; `gcomp` its globular case;
`F.mapSq α hf hg` the image of a square over the boundary named by `hf : F f = f'`, `hg : F g = g'`;
`F.mapUnit A = F_U : U_{F A} ≅ F(U_A)`. Inside `namespace Companion` the horizontal unit is written
`DoubleCategoryStruct.unit` (bare `unit` is `Companion.unit`, Lemma 3.12's companion).
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄ t

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace.DoubleFunctor

open DoubleCategory DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-- A composite on squares at any boundary: `(G ∘ F)(α) = G(F(α))`, by definition of
`DoubleFunctor.comp` (the inner image at its literal boundary). -/
@[simp] theorem comp_mapSq (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B C D : D₀}
    {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D} (α : Sq f g M N)
    {f' : G.obj (F.obj A) ⟶ G.obj (F.obj C)} {g' : G.obj (F.obj B) ⟶ G.obj (F.obj D)}
    (hf : (F.comp G).map f = f') (hg : (F.comp G).map g = g') :
    (F.comp G).mapSq α hf hg = G.mapSq (F.mapSq α rfl rfl) hf hg := rfl

/-- `G(F(α))` with the inner image taken at a boundary `(f', g')` presented by `h₁ : F f = f'`,
`k₁ : F g = g'` equals `G(F(α))` with the inner image at its literal boundary, the two presentations
composed (by `subst`: the boundaries are determined by the proofs). The boundary lemma for the
transport along a composite, where `F(ε)` is taken over `(F f, 𝟙)` through `F.map_id`. -/
theorem mapSq_mapSq (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B C D : D₀}
    {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D} (α : Sq f g M N)
    {f' : F.obj A ⟶ F.obj C} {g' : F.obj B ⟶ F.obj D} (h₁ : F.map f = f') (k₁ : F.map g = g')
    {f'' : G.obj (F.obj A) ⟶ G.obj (F.obj C)} {g'' : G.obj (F.obj B) ⟶ G.obj (F.obj D)}
    (h₂ : G.map f' = f'') (k₂ : G.map g' = g'') :
    G.mapSq (F.mapSq α h₁ k₁) h₂ k₂ =
      G.mapSq (F.mapSq α rfl rfl) ((congrArg G.map h₁).trans h₂) ((congrArg G.map k₁).trans k₂) := by
  subst h₁ k₁
  rfl

end Cattrace.DoubleFunctor

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Companion

section Ext

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- Extensionality for companion structures (the node's "two companion structures are equal when
their 1-cells and their two squares are equal", `def_companion`): the remaining fields are proofs.
The squares live over the 1-cell, so their equalities are `HEq`s; when the 1-cells agree
definitionally, supply `rfl` and `heq_of_eq`. -/
theorem ext {A B : D₀} {f : A ⟶ B} {c c' : Companion f} (h₁ : c.hat = c'.hat)
    (h₂ : HEq c.ε c'.ε) (h₃ : HEq c.η c'.η) : c = c' := by
  obtain ⟨h, ε, η, _, _⟩ := c
  obtain ⟨h', ε', η', _, _⟩ := c'
  dsimp only at h₁ h₂ h₃
  subst h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rfl

end Ext

section Functorial

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
  {E₀' : Type u₄} [Category.{v₄} E₀'] [DoubleCategory.{w₄, v₄'} E₀']

/-- **(a) Identity.** The structure transported along the identity double functor is the given one:
`(1_D)_*(f̂, ε, η) = (f̂, ε then 1_{U_B}⁻¹, 1_{U_A} then η) = (f̂, ε, η)`, the identity functor having
identity constraints (`DoubleFunctor.id`) and acting on squares by `α ↦ α then 1`; vertical
composition is strictly unital (`DoubleCategory.vcomp_id`, `id_vcomp`). -/
theorem map_id {A B : D₀} {f : A ⟶ B} (c : Companion f) : c.map (DoubleFunctor.id D₀) = c :=
  ext rfl
    (heq_of_eq (by
      show vcomp (vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _)
        (idSq (DoubleCategoryStruct.unit B)) _ _ = c.ε
      exact (DoubleCategory.vcomp_id _).trans (DoubleCategory.vcomp_id _)))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit A)) (vcomp c.η (idSq c.hat) _ _) _ _ = c.η
      exact (DoubleCategory.id_vcomp _).trans (DoubleCategory.vcomp_id _)))

/-- **(b) Composites.** `(G ∘ F)_* = G_* ∘ F_*`: the Lemma 3.16 structure for the composite double
functor, whose constraints are `(G ∘ F)_U = G_U then G(F_U)` (`DoubleFunctor.comp_mapUnit`), equals
the structure for `G` applied to the structure for `F`. On the `ε` side,
`G(F(ε)) then (G_U then G(F_U))⁻¹ = G(F(ε)) then G(F_U)⁻¹ then G_U⁻¹ = G(F(ε) then F_U⁻¹) then G_U⁻¹`
by `GlobularIso.trans_inv`, the functoriality of `G` on squares (`DoubleFunctor.mapSq_vcomp'`) and
the associativity of vertical composition (`DoubleCategory.vcomp_gcomp`); on the `η` side,
`(G_U then G(F_U)) then G(F(η)) = G_U then G(F_U then F(η))` likewise (`gcomp_vcomp`). The image
`G(F(ε))` is taken once over `(G F f, 𝟙)` directly and once through `F(ε)` over `(F f, 𝟙)`:
`DoubleFunctor.mapSq_mapSq` identifies the two. -/
theorem map_comp (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B : D₀} {f : A ⟶ B}
    (c : Companion f) : c.map (F.comp G) = (c.map F).map G :=
  ext rfl
    (heq_of_eq (by
      show vcomp (G.mapSq (F.mapSq c.ε rfl rfl) rfl _)
          (gcomp (G.mapSq (F.mapUnit B).inv (G.map_id _) (G.map_id _)) (G.mapUnit (F.obj B)).inv)
          _ _ =
        vcomp (G.mapSq (vcomp (F.mapSq c.ε rfl (F.map_id B)) (F.mapUnit B).inv _ _) rfl
          (G.map_id _)) (G.mapUnit (F.obj B)).inv _ _
      rw [G.mapSq_vcomp' _ _ _ _ rfl (G.map_id _) (G.map_id _) (G.map_id _) (Category.comp_id _)
        (Category.id_comp _) rfl (G.map_id _),
        DoubleFunctor.mapSq_mapSq F G c.ε rfl (F.map_id B) rfl (G.map_id _)]
      exact DoubleCategory.vcomp_gcomp _ _ _ _ _))
    (heq_of_eq (by
      show vcomp (gcomp (G.mapUnit (F.obj A)).hom
            (G.mapSq (F.mapUnit A).hom (G.map_id _) (G.map_id _)))
          (G.mapSq (F.mapSq c.η rfl rfl) _ rfl) _ _ =
        vcomp (G.mapUnit (F.obj A)).hom
          (G.mapSq (vcomp (F.mapUnit A).hom (F.mapSq c.η (F.map_id A) rfl) _ _) (G.map_id _) rfl)
          _ _
      rw [G.mapSq_vcomp' _ _ _ _ (G.map_id _) (G.map_id _) (G.map_id _) rfl (Category.id_comp _)
        (Category.id_comp _) (G.map_id _) rfl,
        DoubleFunctor.mapSq_mapSq F G c.η (F.map_id A) rfl (G.map_id _) rfl]
      exact DoubleCategory.gcomp_vcomp _ _ _ _ _))

/-- **(c) Pairings.** `(F, F')_*(f̂, ε, η) = (F_*(f̂), F'_*(f̂))` with the pair structure of
`Companion.prod` (`def_double_category_prod` (P2)): in `E × E'` every operation is componentwise and
the constraints of the pairing are the pairs `(F_U, F'_U)`, so both squares are pairs on the nose. -/
theorem map_pair (F : DoubleFunctor D₀ E₀) (F' : DoubleFunctor D₀ E₀') {A B : D₀} {f : A ⟶ B}
    (c : Companion f) :
    c.map (DoubleFunctor.pair F F') =
      Companion.prod (g := ((F.map f, F'.map f) : (F.obj A, F'.obj A) ⟶ (F.obj B, F'.obj B)))
        (c.map F) (c.map F') :=
  rfl

/-- **(c) Projections.** `(π₁)_*(d) = d.fst` for a companion `d` of `g` in `D × E`: `π₁` has identity
constraints and acts on squares by the first component, so `(π₁)_*(d) = (d̂.1, ε.1 then 1, 1 then η.1)`. -/
theorem map_fst {P Q : D₀ × E₀} {g : P ⟶ Q} (d : Companion g) :
    d.map (DoubleFunctor.fst D₀ E₀) = d.fst :=
  ext rfl
    (heq_of_eq (by
      show vcomp d.ε.1 (idSq (DoubleCategoryStruct.unit Q.1)) _ _ = d.ε.1
      exact DoubleCategory.vcomp_id _))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit P.1)) d.η.1 _ _ = d.η.1
      exact DoubleCategory.id_vcomp _))

/-- **(c) Projections.** `(π₂)_*(d) = d.snd`. -/
theorem map_snd {P Q : D₀ × E₀} {g : P ⟶ Q} (d : Companion g) :
    d.map (DoubleFunctor.snd D₀ E₀) = d.snd :=
  ext rfl
    (heq_of_eq (by
      show vcomp d.ε.2 (idSq (DoubleCategoryStruct.unit Q.2)) _ _ = d.ε.2
      exact DoubleCategory.vcomp_id _))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit P.2)) d.η.2 _ _ = d.η.2
      exact DoubleCategory.id_vcomp _))

variable {D₀' : Type u₃} [Category.{v₃} D₀'] [DoubleCategory.{w₃, v₃'} D₀']

/-- **(c) Products.** `(F × F')_*(f̂, f̂') = (F_*(f̂), F'_*(f̂'))`: `F × F' = (F ∘ π₁, F' ∘ π₂)`
(`DoubleFunctor.prod_eq_pair`), so this is (c) for the pairing, (b) for the two composites and (c)
for the projections. -/
theorem map_prod (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor D₀' E₀') {A B : D₀} {A' B' : D₀'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (c : Companion f) (c' : Companion f') :
    (Companion.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map (F.prod G) =
      Companion.prod (g := ((F.map f, G.map f') : (F.obj A, G.obj A') ⟶ (F.obj B, G.obj B')))
        (c.map F) (c'.map G) := by
  show Companion.prod (g := ((F.map f, G.map f') : (F.obj A, G.obj A') ⟶ (F.obj B, G.obj B')))
    ((Companion.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map
      ((DoubleFunctor.fst D₀ D₀').comp F))
    ((Companion.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map
      ((DoubleFunctor.snd D₀ D₀').comp G)) = _
  rw [map_comp, map_comp, map_fst, map_snd]
  rfl

/-- **(c) The twist.** `τ_*(f̂, ĝ) = (ĝ, f̂)` with the given structures: `τ = (π₂, π₁)`
(`DoubleFunctor.twist_eq_pair`), so this is (c) for the pairing and the projections. -/
theorem map_twist {A B : D₀} {C E : E₀} {f : A ⟶ B} {g : C ⟶ E} (c : Companion f) (d : Companion g) :
    (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.twist D₀ E₀) =
      Companion.prod (g := ((g, f) : (C, A) ⟶ (E, B))) d c := by
  show Companion.prod (g := ((g, f) : (C, A) ⟶ (E, B)))
    ((Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.snd D₀ E₀))
    ((Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.fst D₀ E₀)) = _
  rw [map_snd, map_fst]
  rfl

/-- **(d) Constant functors.** The constant double functor `c_I : D → E` at an object `I` of `E`
(`DoubleFunctor.const`: every square to `1_{U_I}`, `(c_I)_U = 1_{U_I}`) sends every companion
structure to `(U_I, 1_{U_I}, 1_{U_I})`, Lemma 3.12's structure `Companion.unit I` on `U_I` as a
companion of `1_I = c_I(f)`: `(c_I)_*(f̂, ε, η) = (U_I, (1 then 1) then 1, 1 then (1 then 1))`, and
`1_{U_I} = U_{1_I}` (`DoubleCategory.unitSq_id`). -/
theorem map_const (I : E₀) {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    c.map (DoubleFunctor.const D₀ I) = Companion.unit I :=
  ext rfl
    (heq_of_eq (by
      show vcomp (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _)
        (idSq (DoubleCategoryStruct.unit I)) _ _ = unitSq (𝟙 I)
      exact (DoubleCategory.vcomp_id _).trans
        ((DoubleCategory.vcomp_id _).trans (DoubleCategory.unitSq_id I).symm)))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit I))
        (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _) _ _ =
        unitSq (𝟙 I)
      exact (DoubleCategory.id_vcomp _).trans
        ((DoubleCategory.vcomp_id _).trans (DoubleCategory.unitSq_id I).symm)))

/-- **(d), the reading `c_I = I ∘ !`.** The unique functor `! : D → *` to the terminal double category
(`DoubleFunctor.bang`) sends every companion structure to the unique one there, Lemma 3.12's
structure on its one horizontal 1-cell: every datum of `*` is `PUnit`. -/
theorem map_bang {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    c.map (DoubleFunctor.bang.{w₁, v₁', v₁, u₁, t} D₀) =
      Companion.unit (⟨PUnit.unit⟩ : Discrete PUnit.{t + 1}) :=
  rfl

/-- **(d), the reading `c_I = I ∘ !`** (`DoubleFunctor.bang_comp_ofObj`): the transport along
`I ∘ ! : D → * → E`, with `I = ofObj I` Shulman's functor picking the object `I` (Definition 2.9,
line 358), is Lemma 3.12's structure on `U_I` — by (b), `map_bang` and (d) for `ofObj I = c_I` on `*`.
In a monoidal double category this is the unit functor of the unitors `⊗ ∘ (c_I, 1)`, `⊗ ∘ (1, c_I)`. -/
theorem map_bang_comp_ofObj (I : E₀) {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    c.map ((DoubleFunctor.bang.{w₁, v₁', v₁, u₁, t} D₀).comp (DoubleFunctor.ofObj I)) =
      Companion.unit I := by
  rw [map_comp, map_bang]
  exact map_const I _

/-- The three projections `π₁, π₂, π₃ : D × D × D → D` of `lem_monoidal_double_category_pseudomonoid`
on a companion `T` of `g` in `D × (D × D)`: `(π₁)_*(T) = T.fst`, by (c). -/
theorem map_proj₁ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Companion g) :
    T.map (MonoidalDoubleCategory.proj₁ D₀) = T.fst :=
  map_fst T

/-- `(π₂)_*(T) = T.snd.fst`, by (b) and (c) (`π₂ = π₁ ∘ π₂` on `D × (D × D)`). -/
theorem map_proj₂ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Companion g) :
    T.map (MonoidalDoubleCategory.proj₂ D₀) = T.snd.fst := by
  rw [map_comp, map_snd T]
  exact map_fst _

/-- `(π₃)_*(T) = T.snd.snd`, by (b) and (c). -/
theorem map_proj₃ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Companion g) :
    T.map (MonoidalDoubleCategory.proj₃ D₀) = T.snd.snd := by
  rw [map_comp, map_snd T]
  exact map_snd _

end Functorial

section Tensor

variable {D₀ : Type u₁} [Category.{v₁} D₀] [MonoidalCategory D₀] [DoubleCategory.{w₁, v₁'} D₀]
  [MonoidalDoubleCategory.{w₁, v₁'} D₀]

/-- **(e) Tensor.** For a monoidal double category `D` and any companion `d` of `g : P → Q` in `D × D`,
the structure transported along `⊗ : D × D → D` (`MonoidalDoubleCategory.tensorFunctor D₀`, with
`⊗_U = u`, `lem_monoidal_double_category_pseudomonoid` (a)) is Lemma 3.17's tensor structure on the
pair of its components: `⊗_*(d) = d.fst ⊗ d.snd`, i.e. `((ε.1 ⊗ ε.2) then u⁻¹, u then (η.1 ⊗ η.2))`.
By definition, since `Companion.tensor c d := (c.prod d).map ⊗` (`Companion.tensor_eq_map`,
Shulman's proof of Lemma 3.17, lines 991-993) and `d = d.fst.prod d.snd` (`Companion.prod_fst_snd`).
For a pair `(f̂, ĝ) = c.prod d` the clause is `tensor_eq_map` itself. -/
theorem map_tensorFunctor {P Q : D₀ × D₀} {g : P ⟶ Q} (d : Companion g) :
    d.map (MonoidalDoubleCategory.tensorFunctor D₀) = d.fst.tensor d.snd :=
  rfl

variable {K₀ : Type u₂} [Category.{v₂} K₀] [DoubleCategory.{w₂, v₂'} K₀]

/-- **(f), the step.** For `⊗ ∘ (F, G) : K → D` (`MonoidalDoubleCategory.tensorObj F G`, the tensor of
two double functors), `(⊗ ∘ (F, G))_*(f̂) = F_*(f̂) ⊗ G_*(f̂)` with Lemma 3.17's structure: (b) for the
composite, then (c) for the pairing and (e) for `⊗`, both definitional. -/
theorem map_tensorObj (F G : DoubleFunctor K₀ D₀) {X Y : K₀} {f : X ⟶ Y} (c : Companion f) :
    c.map (MonoidalDoubleCategory.tensorObj F G) = (c.map F).tensor (c.map G) :=
  map_comp (DoubleFunctor.pair F G) (MonoidalDoubleCategory.tensorFunctor D₀) c

/-- **(f)** `(⊗ ∘ (⊗ × 1))_*(f̂₁, f̂₂, f̂₃) = (f̂₁ ⊗ f̂₂) ⊗ f̂₃` with Lemma 3.17's structure applied twice
(`MonoidalDoubleCategory.tensorLeftAssoc`, the source of the associator `a`; the tuple companion
`(f̂₁, (f̂₂, f̂₃))` of `D × (D × D)`). -/
theorem map_tensorLeftAssoc {A₁ B₁ A₂ B₂ A₃ B₃ : D₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (c₁ : Companion f₁) (c₂ : Companion f₂) (c₃ : Companion f₃) :
    (Companion.prod (g := ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))) c₁
        (Companion.prod (g := ((f₂, f₃) : (A₂, A₃) ⟶ (B₂, B₃))) c₂ c₃)).map
      (MonoidalDoubleCategory.tensorLeftAssoc D₀) =
    (c₁.tensor c₂).tensor c₃ := by
  delta MonoidalDoubleCategory.tensorLeftAssoc
  rw [map_tensorObj, map_tensorObj, map_proj₁, map_proj₂, map_proj₃]
  rfl

/-- **(f)** `(⊗ ∘ (1 × ⊗))_*(f̂₁, f̂₂, f̂₃) = f̂₁ ⊗ (f̂₂ ⊗ f̂₃)` with Lemma 3.17's structure applied twice
(`MonoidalDoubleCategory.tensorRightAssoc`, the target of the associator `a`). -/
theorem map_tensorRightAssoc {A₁ B₁ A₂ B₂ A₃ B₃ : D₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (c₁ : Companion f₁) (c₂ : Companion f₂) (c₃ : Companion f₃) :
    (Companion.prod (g := ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))) c₁
        (Companion.prod (g := ((f₂, f₃) : (A₂, A₃) ⟶ (B₂, B₃))) c₂ c₃)).map
      (MonoidalDoubleCategory.tensorRightAssoc D₀) =
    c₁.tensor (c₂.tensor c₃) := by
  delta MonoidalDoubleCategory.tensorRightAssoc
  rw [map_tensorObj, map_tensorObj, map_proj₁, map_proj₂, map_proj₃]
  rfl

/-- **(f)** `(⊗ ∘ (c_I, 1))_*(f̂) = U_I ⊗ f̂` with Lemma 3.12's structure at `U_I` and Lemma 3.17's at
`⊗` (`Companion.unitTensor`; `MonoidalDoubleCategory.tensorUnitLeft`, the source of the left
unitor `l`): (b), (c), (d), (a), (e). -/
theorem map_tensorUnitLeft {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    c.map (MonoidalDoubleCategory.tensorUnitLeft D₀) = Companion.unitTensor (𝟙_ D₀) c := by
  delta MonoidalDoubleCategory.tensorUnitLeft
  rw [map_tensorObj, map_id, map_const]
  rfl

/-- **(f)** `(⊗ ∘ (1, c_I))_*(f̂) = f̂ ⊗ U_I` with Lemma 3.17's structure and Lemma 3.12's at `U_I`
(`Companion.tensorUnit`; `MonoidalDoubleCategory.tensorUnitRight`, the source of the right unitor `r`). -/
theorem map_tensorUnitRight {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    c.map (MonoidalDoubleCategory.tensorUnitRight D₀) = Companion.tensorUnit c (𝟙_ D₀) := by
  delta MonoidalDoubleCategory.tensorUnitRight
  rw [map_tensorObj, map_id, map_const]
  rfl

/-- **(f)** `(⊗ ∘ τ)_*(f̂, ĝ) = ĝ ⊗ f̂` with Lemma 3.17's structure (`MonoidalDoubleCategory.tensorSwap`,
the target of the braiding `s`): (b), (c) for `τ = (π₂, π₁)`, (e). -/
theorem map_tensorSwap {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E} (c : Companion f) (d : Companion g) :
    (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map
      (MonoidalDoubleCategory.tensorSwap D₀) = d.tensor c := by
  delta MonoidalDoubleCategory.tensorSwap
  rw [map_tensorObj, map_snd, map_fst]
  rfl

end Tensor

end Companion

/-! ### Conjoint twins

A conjoint is a companion in `D^{h·op}` and `Conjoint.map` is Lemma 3.16 read there (`CompanionMap`), so
every clause above holds for conjoints with `ε'`, `η'` in place of `ε`, `η`, by the same proofs. Added
2026-11-12 at G2's request for `shulman_symmetric_4_10` step 13 (the dual for conjoints, invoked by
`lem_theta_conjoint_cells` (3)). -/

namespace Conjoint

section Ext

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- Extensionality for conjoint structures: 1-cell and both squares (`HEq`, the squares living over the
1-cell); the remaining fields are proofs. -/
theorem ext {A B : D₀} {f : A ⟶ B} {c c' : Conjoint f} (h₁ : c.check = c'.check)
    (h₂ : HEq c.ε' c'.ε') (h₃ : HEq c.η' c'.η') : c = c' := by
  obtain ⟨h, ε, η, _, _⟩ := c
  obtain ⟨h', ε', η', _, _⟩ := c'
  dsimp only at h₁ h₂ h₃
  subst h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rfl

end Ext

section Functorial

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
  {E₀' : Type u₄} [Category.{v₄} E₀'] [DoubleCategory.{w₄, v₄'} E₀']

/-- **(a) for conjoints.** `(1_D)_*(f̌, ε', η') = (f̌, ε', η')`. -/
theorem map_id {A B : D₀} {f : A ⟶ B} (c : Conjoint f) : c.map (DoubleFunctor.id D₀) = c :=
  ext rfl
    (heq_of_eq (by
      show vcomp (vcomp c.ε' (idSq (DoubleCategoryStruct.unit B)) _ _)
        (idSq (DoubleCategoryStruct.unit B)) _ _ = c.ε'
      exact (DoubleCategory.vcomp_id _).trans (DoubleCategory.vcomp_id _)))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit A)) (vcomp c.η' (idSq c.check) _ _) _ _ = c.η'
      exact (DoubleCategory.id_vcomp _).trans (DoubleCategory.vcomp_id _)))

/-- **(b) for conjoints.** `(G ∘ F)_* = G_* ∘ F_*` on conjoint structures: the proof of
`Companion.map_comp` with the boundaries of `ε'`, `η'` (`Conjoint.mapEps`, `Conjoint.mapEta`). -/
theorem map_comp (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B : D₀} {f : A ⟶ B}
    (c : Conjoint f) : c.map (F.comp G) = (c.map F).map G :=
  ext rfl
    (heq_of_eq (by
      show vcomp (G.mapSq (F.mapSq c.ε' rfl rfl) _ rfl)
          (gcomp (G.mapSq (F.mapUnit B).inv (G.map_id _) (G.map_id _)) (G.mapUnit (F.obj B)).inv)
          _ _ =
        vcomp (G.mapSq (vcomp (F.mapSq c.ε' (F.map_id B) rfl) (F.mapUnit B).inv _ _) (G.map_id _)
          rfl) (G.mapUnit (F.obj B)).inv _ _
      rw [G.mapSq_vcomp' _ _ _ _ (G.map_id _) rfl (G.map_id _) (G.map_id _) (Category.id_comp _)
        (Category.comp_id _) (G.map_id _) rfl,
        DoubleFunctor.mapSq_mapSq F G c.ε' (F.map_id B) rfl (G.map_id _) rfl]
      exact DoubleCategory.vcomp_gcomp _ _ _ _ _))
    (heq_of_eq (by
      show vcomp (gcomp (G.mapUnit (F.obj A)).hom
            (G.mapSq (F.mapUnit A).hom (G.map_id _) (G.map_id _)))
          (G.mapSq (F.mapSq c.η' rfl rfl) rfl _) _ _ =
        vcomp (G.mapUnit (F.obj A)).hom
          (G.mapSq (vcomp (F.mapUnit A).hom (F.mapSq c.η' rfl (F.map_id A)) _ _) rfl (G.map_id _))
          _ _
      rw [G.mapSq_vcomp' _ _ _ _ (G.map_id _) (G.map_id _) rfl (G.map_id _) (Category.id_comp _)
        (Category.id_comp _) rfl (G.map_id _),
        DoubleFunctor.mapSq_mapSq F G c.η' rfl (F.map_id A) rfl (G.map_id _)]
      exact DoubleCategory.gcomp_vcomp _ _ _ _ _))

/-- **(c) for conjoints.** `(F, F')_*(f̌) = (F_*(f̌), F'_*(f̌))` with the pair structure `Conjoint.prod`. -/
theorem map_pair (F : DoubleFunctor D₀ E₀) (F' : DoubleFunctor D₀ E₀') {A B : D₀} {f : A ⟶ B}
    (c : Conjoint f) :
    c.map (DoubleFunctor.pair F F') =
      Conjoint.prod (g := ((F.map f, F'.map f) : (F.obj A, F'.obj A) ⟶ (F.obj B, F'.obj B)))
        (c.map F) (c.map F') :=
  rfl

/-- **(c) for conjoints.** `(π₁)_*(d) = d.fst`. -/
theorem map_fst {P Q : D₀ × E₀} {g : P ⟶ Q} (d : Conjoint g) :
    d.map (DoubleFunctor.fst D₀ E₀) = d.fst :=
  ext rfl
    (heq_of_eq (by
      show vcomp d.ε'.1 (idSq (DoubleCategoryStruct.unit Q.1)) _ _ = d.ε'.1
      exact DoubleCategory.vcomp_id _))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit P.1)) d.η'.1 _ _ = d.η'.1
      exact DoubleCategory.id_vcomp _))

/-- **(c) for conjoints.** `(π₂)_*(d) = d.snd`. -/
theorem map_snd {P Q : D₀ × E₀} {g : P ⟶ Q} (d : Conjoint g) :
    d.map (DoubleFunctor.snd D₀ E₀) = d.snd :=
  ext rfl
    (heq_of_eq (by
      show vcomp d.ε'.2 (idSq (DoubleCategoryStruct.unit Q.2)) _ _ = d.ε'.2
      exact DoubleCategory.vcomp_id _))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit P.2)) d.η'.2 _ _ = d.η'.2
      exact DoubleCategory.id_vcomp _))

variable {D₀' : Type u₃} [Category.{v₃} D₀'] [DoubleCategory.{w₃, v₃'} D₀']

/-- **(c) for conjoints.** `(F × F')_*(f̌, f̌') = (F_*(f̌), F'_*(f̌'))`. -/
theorem map_prod (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor D₀' E₀') {A B : D₀} {A' B' : D₀'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (c : Conjoint f) (c' : Conjoint f') :
    (Conjoint.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map (F.prod G) =
      Conjoint.prod (g := ((F.map f, G.map f') : (F.obj A, G.obj A') ⟶ (F.obj B, G.obj B')))
        (c.map F) (c'.map G) := by
  show Conjoint.prod (g := ((F.map f, G.map f') : (F.obj A, G.obj A') ⟶ (F.obj B, G.obj B')))
    ((Conjoint.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map
      ((DoubleFunctor.fst D₀ D₀').comp F))
    ((Conjoint.prod (g := ((f, f') : (A, A') ⟶ (B, B'))) c c').map
      ((DoubleFunctor.snd D₀ D₀').comp G)) = _
  rw [map_comp, map_comp, map_fst, map_snd]
  rfl

/-- **(c) for conjoints.** `τ_*(f̌, ǧ) = (ǧ, f̌)`. -/
theorem map_twist {A B : D₀} {C E : E₀} {f : A ⟶ B} {g : C ⟶ E} (c : Conjoint f) (d : Conjoint g) :
    (Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.twist D₀ E₀) =
      Conjoint.prod (g := ((g, f) : (C, A) ⟶ (E, B))) d c := by
  show Conjoint.prod (g := ((g, f) : (C, A) ⟶ (E, B)))
    ((Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.snd D₀ E₀))
    ((Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map (DoubleFunctor.fst D₀ E₀)) = _
  rw [map_snd, map_fst]
  rfl

/-- **(d) for conjoints.** `(c_I)_*(f̌, ε', η') = (U_I, 1_{U_I}, 1_{U_I})`, Lemma 3.12's conjoint structure
`Conjoint.unit I`. -/
theorem map_const (I : E₀) {A B : D₀} {f : A ⟶ B} (c : Conjoint f) :
    c.map (DoubleFunctor.const D₀ I) = Conjoint.unit I :=
  ext rfl
    (heq_of_eq (by
      show vcomp (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _)
        (idSq (DoubleCategoryStruct.unit I)) _ _ = unitSq (𝟙 I)
      exact (DoubleCategory.vcomp_id _).trans
        ((DoubleCategory.vcomp_id _).trans (DoubleCategory.unitSq_id I).symm)))
    (heq_of_eq (by
      show vcomp (idSq (DoubleCategoryStruct.unit I))
        (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _) _ _ =
        unitSq (𝟙 I)
      exact (DoubleCategory.id_vcomp _).trans
        ((DoubleCategory.vcomp_id _).trans (DoubleCategory.unitSq_id I).symm)))

/-- **(d) for conjoints**, the reading `c_I = I ∘ !`: `!` sends every conjoint structure to the unique
one of the terminal double category. -/
theorem map_bang {A B : D₀} {f : A ⟶ B} (c : Conjoint f) :
    c.map (DoubleFunctor.bang.{w₁, v₁', v₁, u₁, t} D₀) =
      Conjoint.unit (⟨PUnit.unit⟩ : Discrete PUnit.{t + 1}) :=
  rfl

/-- **(d) for conjoints**, the reading `c_I = I ∘ !` (`DoubleFunctor.bang_comp_ofObj`). -/
theorem map_bang_comp_ofObj (I : E₀) {A B : D₀} {f : A ⟶ B} (c : Conjoint f) :
    c.map ((DoubleFunctor.bang.{w₁, v₁', v₁, u₁, t} D₀).comp (DoubleFunctor.ofObj I)) =
      Conjoint.unit I := by
  rw [map_comp, map_bang]
  exact map_const I _

/-- `(π₁)_*(T) = T.fst` for a conjoint `T` of `g` in `D × (D × D)`. -/
theorem map_proj₁ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Conjoint g) :
    T.map (MonoidalDoubleCategory.proj₁ D₀) = T.fst :=
  map_fst T

/-- `(π₂)_*(T) = T.snd.fst`. -/
theorem map_proj₂ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Conjoint g) :
    T.map (MonoidalDoubleCategory.proj₂ D₀) = T.snd.fst := by
  rw [map_comp, map_snd T]
  exact map_fst _

/-- `(π₃)_*(T) = T.snd.snd`. -/
theorem map_proj₃ {P Q : D₀ × D₀ × D₀} {g : P ⟶ Q} (T : Conjoint g) :
    T.map (MonoidalDoubleCategory.proj₃ D₀) = T.snd.snd := by
  rw [map_comp, map_snd T]
  exact map_snd _

end Functorial

section Tensor

variable {D₀ : Type u₁} [Category.{v₁} D₀] [MonoidalCategory D₀] [DoubleCategory.{w₁, v₁'} D₀]
  [MonoidalDoubleCategory.{w₁, v₁'} D₀]

/-- **(e) for conjoints.** `⊗_*(d) = d.fst ⊗ d.snd` for any conjoint `d` of `g` in `D × D`
(`Conjoint.tensor`, Lemma 3.17 in `D^{h·op}`); by definition. -/
theorem map_tensorFunctor {P Q : D₀ × D₀} {g : P ⟶ Q} (d : Conjoint g) :
    d.map (MonoidalDoubleCategory.tensorFunctor D₀) = d.fst.tensor d.snd :=
  rfl

variable {K₀ : Type u₂} [Category.{v₂} K₀] [DoubleCategory.{w₂, v₂'} K₀]

/-- **(f) for conjoints.** `(⊗ ∘ (F, G))_*(f̌) = F_*(f̌) ⊗ G_*(f̌)`. -/
theorem map_tensorObj (F G : DoubleFunctor K₀ D₀) {X Y : K₀} {f : X ⟶ Y} (c : Conjoint f) :
    c.map (MonoidalDoubleCategory.tensorObj F G) = (c.map F).tensor (c.map G) :=
  map_comp (DoubleFunctor.pair F G) (MonoidalDoubleCategory.tensorFunctor D₀) c

/-- **(f) for conjoints.** `(⊗ ∘ (⊗ × 1))_*(f̌₁, f̌₂, f̌₃) = (f̌₁ ⊗ f̌₂) ⊗ f̌₃`. -/
theorem map_tensorLeftAssoc {A₁ B₁ A₂ B₂ A₃ B₃ : D₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (c₁ : Conjoint f₁) (c₂ : Conjoint f₂) (c₃ : Conjoint f₃) :
    (Conjoint.prod (g := ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))) c₁
        (Conjoint.prod (g := ((f₂, f₃) : (A₂, A₃) ⟶ (B₂, B₃))) c₂ c₃)).map
      (MonoidalDoubleCategory.tensorLeftAssoc D₀) =
    (c₁.tensor c₂).tensor c₃ := by
  delta MonoidalDoubleCategory.tensorLeftAssoc
  rw [map_tensorObj, map_tensorObj, map_proj₁, map_proj₂, map_proj₃]
  rfl

/-- **(f) for conjoints.** `(⊗ ∘ (1 × ⊗))_*(f̌₁, f̌₂, f̌₃) = f̌₁ ⊗ (f̌₂ ⊗ f̌₃)`. -/
theorem map_tensorRightAssoc {A₁ B₁ A₂ B₂ A₃ B₃ : D₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (c₁ : Conjoint f₁) (c₂ : Conjoint f₂) (c₃ : Conjoint f₃) :
    (Conjoint.prod (g := ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))) c₁
        (Conjoint.prod (g := ((f₂, f₃) : (A₂, A₃) ⟶ (B₂, B₃))) c₂ c₃)).map
      (MonoidalDoubleCategory.tensorRightAssoc D₀) =
    c₁.tensor (c₂.tensor c₃) := by
  delta MonoidalDoubleCategory.tensorRightAssoc
  rw [map_tensorObj, map_tensorObj, map_proj₁, map_proj₂, map_proj₃]
  rfl

/-- **(f) for conjoints.** `(⊗ ∘ (c_I, 1))_*(f̌) = U_I ⊗ f̌` with Lemma 3.12's conjoint structure at `U_I`
(the library has no `Conjoint.unitTensor`; the right-hand side is written out). -/
theorem map_tensorUnitLeft {A B : D₀} {f : A ⟶ B} (c : Conjoint f) :
    c.map (MonoidalDoubleCategory.tensorUnitLeft D₀) = (Conjoint.unit (𝟙_ D₀)).tensor c := by
  delta MonoidalDoubleCategory.tensorUnitLeft
  rw [map_tensorObj, map_id, map_const]
  rfl

/-- **(f) for conjoints.** `(⊗ ∘ (1, c_I))_*(f̌) = f̌ ⊗ U_I`. -/
theorem map_tensorUnitRight {A B : D₀} {f : A ⟶ B} (c : Conjoint f) :
    c.map (MonoidalDoubleCategory.tensorUnitRight D₀) = c.tensor (Conjoint.unit (𝟙_ D₀)) := by
  delta MonoidalDoubleCategory.tensorUnitRight
  rw [map_tensorObj, map_id, map_const]
  rfl

/-- **(f) for conjoints.** `(⊗ ∘ τ)_*(f̌, ǧ) = ǧ ⊗ f̌`. -/
theorem map_tensorSwap {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E} (c : Conjoint f) (d : Conjoint g) :
    (Conjoint.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d).map
      (MonoidalDoubleCategory.tensorSwap D₀) = d.tensor c := by
  delta MonoidalDoubleCategory.tensorSwap
  rw [map_tensorObj, map_snd, map_fst]
  rfl

end Tensor

end Conjoint

end Cattrace.DoubleCategory
