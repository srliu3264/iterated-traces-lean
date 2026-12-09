import Cattrace.DoubleCategory.Companion

/-!
# Fibrant double categories

DAG node `def_fibrant_double_category`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 3.4
(lines 618-621: "We say that a double category is fibrant if every vertical 1-morphism has both a
companion and a conjoint"), Remark 3.5 (lines 623-629: in [shulman:frbi] fibrant double categories
were called framed bicategories) and Examples 3.6 (`Mod`, `nCob`, `Prof` are fibrant; the companion
of a ring homomorphism `f : A → B` is `B` as an `(A, B)`-bimodule via `f` on the left, its conjoint
dually). The paper (Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`) states the
same definition at line 2394 (`defn:fibrant_double_category`, citing [Defn. 3.4]) and its Lemma at
line 2397 ("the companions and conjoints are the base change objects").

## The chosen form

Shulman's Theorems 4.6 and 5.1 use a fibrant double category *with chosen companions and conjoints*
(the node: "a function assigning to every vertical `f` a companion `(f̂, ε, η)` and a conjoint
`(f̌, ε', η')`; two choices give canonically isomorphic results, Lemmas 3.8 and 4.8, so the choice is
immaterial up to the θ-isomorphisms"). So `Fibrant D₀` is a class on the type of objects beside
`DoubleCategory D₀`, in the house style of `Bicategory B`, carrying the two choice functions as data;
`Mod(C)` on `Mon C` (`lem_mod_double_category_fibrant`) and `D × E` are instances, and Theorem 5.1
takes `[SymmetricMonoidalDoubleCategory D₀] [Fibrant D₀]`. The literal Definition 3.4, mere existence,
is `Fibrant.ofNonempty` (a choice, `Classical.choice`), and conversely every instance gives existence.
The API the θ-lemmas (`shulman_symmetric_3_8`, `3_13`, ..., `4_6`) use: `hat f`, `check f` and their four
squares `hatEps f`, `hatEta f`, `checkEps f`, `checkEta f`, with the equations (C1), (C2), (C1'), (C2')
of `Cattrace.DoubleCategory.Companion` restated on them.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

/-- A **fibrant** double category with chosen companions and conjoints (Shulman, Definition 3.4,
lines 618-621, in the form his Theorems 4.6 and 5.1 use; the paper, line 2394): for every vertical
1-morphism `f : A ⟶ B` of `D₀` a chosen companion `(f̂, ε_f, η_f)` and a chosen conjoint
`(f̌, ε'_f, η'_f)` (`Cattrace.DoubleCategory.Companion`, `Conjoint`). A class on the type `D₀` of
objects beside `DoubleCategory D₀`; the choice is immaterial up to the canonical isomorphisms θ
(Shulman Lemmas 3.8, 4.8). -/
class Fibrant (D₀ : Type u) [Category.{v} D₀] [DoubleCategory.{w, v'} D₀] where
  /-- The chosen companion `(f̂, ε_f, η_f)` of every vertical 1-morphism `f`. -/
  companion : ∀ {A B : D₀} (f : A ⟶ B), Companion f
  /-- The chosen conjoint `(f̌, ε'_f, η'_f)` of every vertical 1-morphism `f`. -/
  conjoint : ∀ {A B : D₀} (f : A ⟶ B), Conjoint f

namespace Fibrant

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀] [Fibrant.{w, v', v, u} D₀]

section API

variable {A B : D₀} (f : A ⟶ B)

/-- The chosen companion 1-cell `f̂ : A ⇸ B` of `f` (Shulman's `\fhat`). -/
abbrev hat : Hor A B := (companion f).hat

/-- The chosen conjoint 1-cell `f̌ : B ⇸ A` of `f` (Shulman's `\fchk`). -/
abbrev check : Hor B A := (conjoint f).check

/-- The square `ε_f : f̂ → U_B` over `(f, 𝟙 B)` of the chosen companion. -/
abbrev hatEps : Sq f (𝟙 B) (hat f) (unit B) := (companion f).ε

/-- The square `η_f : U_A → f̂` over `(𝟙 A, f)` of the chosen companion. -/
abbrev hatEta : Sq (𝟙 A) f (unit A) (hat f) := (companion f).η

/-- The square `ε'_f : f̌ → U_B` over `(𝟙 B, f)` of the chosen conjoint. -/
abbrev checkEps : Sq (𝟙 B) f (check f) (unit B) := (conjoint f).ε'

/-- The square `η'_f : U_A → f̌` over `(f, 𝟙 A)` of the chosen conjoint. -/
abbrev checkEta : Sq f (𝟙 A) (unit A) (check f) := (conjoint f).η'

/-- (C1) for the chosen companion: `η_f` then `ε_f` is `U_f`. -/
theorem hat_vcomp_eq :
    vcomp (hatEta f) (hatEps f) (Category.id_comp f) (Category.comp_id f) = unitSq f :=
  (companion f).vcomp_eq

/-- (C2) for the chosen companion: `η_f ⊙ₘ ε_f = l_f̂` then `r_f̂⁻¹`. -/
theorem hat_hcomp_eq :
    hcompSq (hatEta f) (hatEps f) = gcomp (leftUnitor (hat f)).hom (rightUnitor (hat f)).inv :=
  (companion f).hcomp_eq

/-- (C1') for the chosen conjoint: `η'_f` then `ε'_f` is `U_f`. -/
theorem check_vcomp_eq :
    vcomp (checkEta f) (checkEps f) (Category.comp_id f) (Category.id_comp f) = unitSq f :=
  (conjoint f).vcomp_eq

/-- (C2') for the chosen conjoint: `ε'_f ⊙ₘ η'_f = r_f̌` then `l_f̌⁻¹`. -/
theorem check_hcomp_eq :
    hcompSq (checkEps f) (checkEta f) =
      gcomp (rightUnitor (check f)).hom (leftUnitor (check f)).inv :=
  (conjoint f).hcomp_eq

end API

end Fibrant

/-- The literal Definition 3.4 (every vertical 1-morphism *has* a companion and a conjoint, lines
618-621) yields the chosen form by choosing one of each (`Classical.choice`); the converse is
`Fibrant.nonempty_companion`, `Fibrant.nonempty_conjoint`. -/
@[instance_reducible] noncomputable def Fibrant.ofNonempty {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]
    (hc : ∀ {A B : D₀} (f : A ⟶ B), Nonempty (Companion f))
    (hj : ∀ {A B : D₀} (f : A ⟶ B), Nonempty (Conjoint f)) : Fibrant D₀ where
  companion f := Classical.choice (hc f)
  conjoint f := Classical.choice (hj f)

/-- In a fibrant double category every vertical 1-morphism has a companion (Definition 3.4). -/
theorem Fibrant.nonempty_companion {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]
    [Fibrant.{w, v', v, u} D₀] {A B : D₀} (f : A ⟶ B) : Nonempty (Companion f) :=
  ⟨Fibrant.companion f⟩

/-- In a fibrant double category every vertical 1-morphism has a conjoint (Definition 3.4). -/
theorem Fibrant.nonempty_conjoint {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]
    [Fibrant.{w, v', v, u} D₀] {A B : D₀} (f : A ⟶ B) : Nonempty (Conjoint f) :=
  ⟨Fibrant.conjoint f⟩

end Cattrace.DoubleCategory

