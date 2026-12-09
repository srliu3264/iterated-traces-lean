import Cattrace.DoubleCategory.Basic

/-!
# Companions and conjoints in a double category

DAG node `def_companion`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 3.1
(`def:companion`, lines 539-602: the companion `f̂` of a vertical 1-morphism `f` with its two
2-morphisms and the two equations (3.2), `eq:compeqn`, lines 558-597; the conjoint `f̌` as a
companion in `D^{h·op}`, lines 598-602), Remark 3.3 (lines 604-608: the second equation "requires
an insertion of unit isomorphisms to make sense") and lines 609-617 (history: the form of the
definition is due to Grandis–Paré and Dawson–Paré–Pronk). The paper (Campbell–Ponto,
`literature/iterated_traces-src/iterated_traces.tex`, lines 2378-2392) gives the same definition,
citing Shulman's [Defn. 3.1] and [Eqn. 3.2].

## Conventions (those of `Cattrace.DoubleCategory.Basic`)

* `Sq f g M N` is the square with top `M`, bottom `N`, left `f`, right `g`; `vcomp α β hf hg` the
  vertical composite "`α` then `β`" over the boundary named by the proofs `hf`, `hg`; `α ⊙ₘ β` the
  horizontal composite of squares and `M ⊙ N` that of 1-cells, both in diagrammatic order.
* The node's equation (C1), "`η` then `ε` `= Sq.cast (comp_id f)⁻¹ (id_comp f)⁻¹ U_f`", is stated as
  the module `Basic` states every equation whose boundaries agree only by a law of `D₀`: the vertical
  composite is formed over the boundary `(f, f)` with the proofs `𝟙 A ≫ f = f`, `f ≫ 𝟙 B = f`, and
  compared with `U_f` in the one type `Sq f f (unit A) (unit B)` (the two readings are equivalent,
  `Basic`'s docstring "Boundaries of vertical composites"). The equation (C2) is globular and needs no
  transport: `η ⊙ₘ ε : Sq (𝟙 A) (𝟙 B) (U_A ⊙ f̂) (f̂ ⊙ U_B)` is compared with `l_f̂` then `r_f̂⁻¹`, the unit
  isomorphisms of Remark 3.3 written out.
* The conjoint is stated directly, with the squares of `D^{h·op}` read back in `D` (horizontal
  1-cells reversed, vertical 1-morphisms kept), as the node prescribes, so that the horizontally
  opposite double category need not be defined.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- A **companion** of a vertical 1-morphism `f : A ⟶ B` (Shulman, Definition 3.1, lines 539-597;
the paper, line 2378): a horizontal 1-cell `f̂ : A ⇸ B` with two squares, `ε : f̂ → U_B` over
`(f, 𝟙 B)` (top `f̂`, bottom `U_B`, left `f`, right identity: the first diagram of line 543) and
`η : U_A → f̂` over `(𝟙 A, f)` (top `U_A`, bottom `f̂`, left identity, right `f`: the second), such that
(C1) `η` then `ε` is the unit square `U_f` (the first equation (3.2), lines 558-568; the vertical
composite lives over `(𝟙 A ≫ f, f ≫ 𝟙 B)`, compared with `U_f` over `(f, f)` through the unit laws
of `D₀`, which `vcomp` takes as its boundary proofs) and (C2) `η ⊙ₘ ε : U_A ⊙ f̂ → f̂ ⊙ U_B` is the
composite of the unit isomorphisms `l_f̂ : U_A ⊙ f̂ ≅ f̂` and `r_f̂⁻¹ : f̂ ≅ f̂ ⊙ U_B` (the second
equation (3.2), lines 569-597, read with the unit isomorphisms inserted as Remark 3.3, lines
604-608, says it must be). In `Mod(C)` the companion of a monoid map `f : A → B` is the base-change
bimodule `_A B_B` (`Cattrace.Bimod.baseChangeLeft`; Shulman's Examples 3.6). -/
structure Companion {A B : D₀} (f : A ⟶ B) where
  /-- The horizontal 1-cell `f̂ : A ⇸ B`. -/
  hat : Hor A B
  /-- The square `ε : f̂ → U_B` over `(f, 𝟙 B)`. -/
  ε : Sq f (𝟙 B) hat (unit B)
  /-- The square `η : U_A → f̂` over `(𝟙 A, f)`. -/
  η : Sq (𝟙 A) f (unit A) hat
  /-- (C1): `η` then `ε` equals `U_f`, over the boundary `(f, f)` given by the unit laws of `D₀`. -/
  vcomp_eq : vcomp η ε (Category.id_comp f) (Category.comp_id f) = unitSq f
  /-- (C2): `η ⊙ₘ ε = l_f̂` then `r_f̂⁻¹`, as globular squares `U_A ⊙ f̂ → f̂ ⊙ U_B`. -/
  hcomp_eq : hcompSq η ε = gcomp (leftUnitor hat).hom (rightUnitor hat).inv

/-- A **conjoint** of a vertical 1-morphism `f : A ⟶ B` (Shulman, Definition 3.1, lines 598-602: "a
companion of `f` in the double category `D^{h·op}` obtained by reversing the horizontal 1-cells, but
not the vertical 1-morphisms"), stated directly in `D`: a horizontal 1-cell `f̌ : B ⇸ A` with two
squares, `ε' : f̌ → U_B` over `(𝟙 B, f)` (top `f̌ : B ⇸ A`, bottom `U_B`, left identity, right `f`) and
`η' : U_A → f̌` over `(f, 𝟙 A)` (top `U_A`, bottom `f̌`, left `f`, right identity), such that (C1') `η'`
then `ε'` is `U_f` (over `(f ≫ 𝟙 B, 𝟙 A ≫ f) = (f, f)` through the unit laws of `D₀`) and (C2')
`ε' ⊙ₘ η' : f̌ ⊙ U_A → U_B ⊙ f̌` is `r_f̌` then `l_f̌⁻¹` (the two equations (3.2) read in `D^{h·op}`, where
`⊙` is reversed and the unit isomorphisms exchange roles). In `Mod(C)` the conjoint of a monoid map
`f : A → B` is the base-change bimodule `_B B_A` (`Cattrace.Bimod.baseChangeRight`; Shulman's
Examples 3.6). -/
structure Conjoint {A B : D₀} (f : A ⟶ B) where
  /-- The horizontal 1-cell `f̌ : B ⇸ A`. -/
  check : Hor B A
  /-- The square `ε' : f̌ → U_B` over `(𝟙 B, f)`. -/
  ε' : Sq (𝟙 B) f check (unit B)
  /-- The square `η' : U_A → f̌` over `(f, 𝟙 A)`. -/
  η' : Sq f (𝟙 A) (unit A) check
  /-- (C1'): `η'` then `ε'` equals `U_f`, over the boundary `(f, f)` given by the unit laws of `D₀`. -/
  vcomp_eq : vcomp η' ε' (Category.comp_id f) (Category.id_comp f) = unitSq f
  /-- (C2'): `ε' ⊙ₘ η' = r_f̌` then `l_f̌⁻¹`, as globular squares `f̌ ⊙ U_A → U_B ⊙ f̌`. -/
  hcomp_eq : hcompSq ε' η' = gcomp (rightUnitor check).hom (leftUnitor check).inv

namespace Companion

/-- Transport of a companion structure along an equality `h : f = g` of vertical 1-morphisms, without
`Eq.rec`: the 1-cell is `c.hat`, `ε := ε` then `1_{U_B}` over `(f ≫ 𝟙 B, 𝟙 B ≫ 𝟙 B) = (g, 𝟙 B)` and
`η := η` then `1_{f̂}` over `(𝟙 A ≫ 𝟙 A, f ≫ 𝟙 B) = (𝟙 A, g)`, the boundary witnesses carrying `h`. (C1):
`(η` then `1)` then `(ε` then `1) = (η` then `ε)` then `1 = U_f` then `U_{1_B} = U_{f ≫ 𝟙 B} = U_g` (`vcomp_assoc`,
`id_vcomp`, (C1) for `c`, `unitSq_id`, `unitSq_comp`); (C2): `(η` then `1) ⊙ₘ (ε` then `1) = (η ⊙ₘ ε)` then
`(1 ⊙ₘ 1) = η ⊙ₘ ε` (interchange, `hcompSq_id`, `vcomp_id`) and (C2) for `c`. (Moved here from
`Cattrace.DoubleCategory.ThetaUnit`, where it was first written, so that every user of companions has it.) -/
def cast {A B : D₀} {f g : A ⟶ B} (h : f = g) (c : Companion f) : Companion g where
  hat := c.hat
  ε := vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) ((Category.comp_id f).trans h) (Category.comp_id (𝟙 B))
  η := vcomp c.η (idSq c.hat) (Category.comp_id (𝟙 A)) ((Category.comp_id f).trans h)
  vcomp_eq := by
    rw [vcomp_assoc c.η (idSq c.hat) (vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) ((Category.comp_id f).trans h)
          (Category.comp_id (𝟙 B))) (Category.comp_id (𝟙 A)) ((Category.comp_id f).trans h)
        (Category.id_comp g) (Category.id_comp (𝟙 B)) (Category.id_comp g) (Category.comp_id g)
        (Category.id_comp g) ((Category.comp_id f).trans h),
      id_vcomp,
      ← vcomp_assoc c.η c.ε (idSq (DoubleCategoryStruct.unit B)) (Category.id_comp f) (Category.comp_id f)
        ((Category.comp_id f).trans h) (Category.comp_id (𝟙 B)) ((Category.comp_id f).trans h)
        ((Category.comp_id f).trans h) (Category.id_comp g) ((Category.comp_id f).trans h),
      c.vcomp_eq, ← unitSq_id, ← unitSq_comp ((Category.comp_id f).trans h)]
  hcomp_eq := by
    rw [hcompSq_vcomp c.η c.ε (idSq c.hat) (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id (𝟙 A))
        ((Category.comp_id f).trans h) (Category.comp_id (𝟙 B)),
      hcompSq_id, vcomp_id, c.hcomp_eq]

@[simp] theorem cast_hat {A B : D₀} {f g : A ⟶ B} (h : f = g) (c : Companion f) : (c.cast h).hat = c.hat := rfl

end Companion

namespace Conjoint

/-- Transport of a conjoint structure along an equality `h : f = g` of vertical 1-morphisms, the dual
of `Companion.cast` (the squares of `D^{h·op}` read in `D`): the 1-cell is `c.check`, `ε' := ε'` then
`1_{U_B}` over `(𝟙 B ≫ 𝟙 B, f ≫ 𝟙 B) = (𝟙 B, g)` and `η' := η'` then `1_{f̌}` over `(f ≫ 𝟙 B, 𝟙 A ≫ 𝟙 A) = (g, 𝟙 A)`;
(C1') and (C2') by the same laws as for `Companion.cast`. -/
def cast {A B : D₀} {f g : A ⟶ B} (h : f = g) (c : Conjoint f) : Conjoint g where
  check := c.check
  ε' := vcomp c.ε' (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id (𝟙 B)) ((Category.comp_id f).trans h)
  η' := vcomp c.η' (idSq c.check) ((Category.comp_id f).trans h) (Category.comp_id (𝟙 A))
  vcomp_eq := by
    rw [vcomp_assoc c.η' (idSq c.check) (vcomp c.ε' (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id (𝟙 B))
          ((Category.comp_id f).trans h)) ((Category.comp_id f).trans h) (Category.comp_id (𝟙 A))
        (Category.id_comp (𝟙 B)) (Category.id_comp g) (Category.comp_id g) (Category.id_comp g)
        ((Category.comp_id f).trans h) (Category.id_comp g),
      id_vcomp,
      ← vcomp_assoc c.η' c.ε' (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id f) (Category.id_comp f)
        (Category.comp_id (𝟙 B)) ((Category.comp_id f).trans h) ((Category.comp_id f).trans h)
        ((Category.comp_id f).trans h) ((Category.comp_id f).trans h) (Category.id_comp g),
      c.vcomp_eq, ← unitSq_id, ← unitSq_comp ((Category.comp_id f).trans h)]
  hcomp_eq := by
    rw [hcompSq_vcomp c.ε' c.η' (idSq (DoubleCategoryStruct.unit B)) (idSq c.check) (Category.comp_id (𝟙 B))
        ((Category.comp_id f).trans h) (Category.comp_id (𝟙 A)),
      hcompSq_id, vcomp_id, c.hcomp_eq]

@[simp] theorem cast_check {A B : D₀} {f g : A ⟶ B} (h : f = g) (c : Conjoint f) : (c.cast h).check = c.check :=
  rfl

end Conjoint

end Cattrace.DoubleCategory
