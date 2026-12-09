import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.UnitorsEqual

/-!
# The horizontal unit as a companion of the identity

DAG node `shulman_symmetric_3_12`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.12
(`thm:comp-unit`, lines 821-827): "`U_A : A ⇸ A` is always a companion of `1_A : A → A` in a
canonical way. We take both defining 2-morphisms to be `1_{U_A}`; the truth of (3.2) is evident."
The same `U_A` is a conjoint of `1_A`, with the same two squares (the lemma read in `D^{h·op}`).

With `ε = η = 1_{U_A} = U_{1_A}` (`DoubleCategory.unitSq_id`), the two equations (3.2) of
`Cattrace.DoubleCategory.Companion` are:

* (C1) `1_{U_A}` then `1_{U_A}` `= U_{1_A}`: the unit law of vertical composition
  (`DoubleCategory.vcomp_id`), or the functoriality of `U` (`DoubleCategory.unitSq_comp`);
* (C2) `1_{U_A} ⊙ₘ 1_{U_A} = l_{U_A}` then `r_{U_A}⁻¹`: the left side is `1_{U_A ⊙ U_A}` by the
  functoriality of `⊙` (`DoubleCategory.hcompSq_id`), and the right side is `1_{U_A ⊙ U_A}` because
  `l_{U_A} = r_{U_A}` (`Cattrace.DoubleCategory.leftUnitor_unit_eq_rightUnitor_unit`, the double
  category form of `CategoryTheory.Bicategory.unitors_equal`) and `r_{U_A}` then `r_{U_A}⁻¹` is the
  identity (`GlobularIso.hom_inv_id`). This is the "insertion of unit isomorphisms" of Shulman's
  Remark 3.3 that makes (3.2) "evident".

The identity `l_{U_A} = r_{U_A}` is not among the axioms of `Cattrace.DoubleCategory` (no more than
`λ_ (𝟙 a) = ρ_ (𝟙 a)` is an axiom of a bicategory); it follows from the pentagon, the triangle and
the naturality of `a`, `l`, `r` by Kelly's argument, and it is `Bicategory.unitors_equal` in the
horizontal bicategory `H(D)` (node `def_horizontal_bicategory`, whose unitors are `l`, `r` read as
2-cells). It is the node `lem_double_category_unitors_equal`, module
`Cattrace.DoubleCategory.UnitorsEqual`, stated there as a named theorem with that proof in its
docstring and a `sorry` (AGENTS.md §5): once `H(D)` is landed it is one line, and it can also be
proved directly from the axioms of `Cattrace.DoubleCategory.Basic` along the docstring.

Conventions are those of `Cattrace.DoubleCategory.Basic`: `vcomp α β hf hg` is "`α` then `β`" over
the boundary named by `hf`, `hg`; `gcomp` is `vcomp` of globular squares; `α ⊙ₘ β` the horizontal
composite of squares; `unit A = U_A`, `unitSq f = U_f`, `idSq M = 1_M`.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- `U_{1_A}` then `U_{1_A}` is `U_{1_A}`, over the boundary `(1_A ≫ 1_A, 1_A ≫ 1_A) = (1_A, 1_A)`:
equation (C1) of Shulman's Lemma 3.12, the functoriality of `U` (`unitSq_comp`), equivalently the
unit law `vcomp_id` after `unitSq_id`. (The two boundary proofs may be any proofs of
`𝟙 A ≫ 𝟙 A = 𝟙 A`, by proof irrelevance; `Companion.unit` and `Conjoint.unit` use them in the two
orders their fields ask for.) -/
theorem vcomp_unitSq_id_unitSq_id (A : D₀) (h k : 𝟙 A ≫ 𝟙 A = 𝟙 A) :
    vcomp (unitSq (𝟙 A)) (unitSq (𝟙 A)) h k = unitSq (𝟙 A) :=
  (unitSq_comp h).symm

/-- `U_{1_A} ⊙ₘ U_{1_A}` is the identity square of `U_A ⊙ U_A`: `unitSq_id` and the functoriality of
`⊙` (`hcompSq_id`); the left side of equation (C2) of Shulman's Lemma 3.12. -/
theorem hcompSq_unitSq_id_unitSq_id (A : D₀) :
    hcompSq (unitSq (𝟙 A)) (unitSq (𝟙 A)) = idSq (unit A ⊙ unit A) := by
  rw [unitSq_id, hcompSq_id]

/-- **Shulman's Lemma 3.12** (`smbicat.tex` lines 821-827; node `shulman_symmetric_3_12`): the
horizontal unit `U_A : A ⇸ A` is a companion of the identity `1_A : A → A`, with both companion
squares `ε = η = 1_{U_A} = U_{1_A}`. (C1) is `vcomp_unitSq_id_unitSq_id`; (C2) is
`hcompSq_unitSq_id_unitSq_id` together with `l_{U_A} = r_{U_A}`
(`leftUnitor_unit_eq_rightUnitor_unit`) and `r_{U_A}` then `r_{U_A}⁻¹ = 1`
(`GlobularIso.hom_inv_id`).
In `Mod(C)` this is the regular bimodule `_A A_A` as the companion of `1_A`
(`Cattrace.Bimod.baseChangeLeft_id`). -/
def Companion.unit (A : D₀) : Companion (𝟙 A) where
  hat := DoubleCategoryStruct.unit A
  ε := unitSq (𝟙 A)
  η := unitSq (𝟙 A)
  vcomp_eq := vcomp_unitSq_id_unitSq_id A _ _
  hcomp_eq := by
    rw [hcompSq_unitSq_id_unitSq_id, leftUnitor_unit_eq_rightUnitor_unit,
      (rightUnitor (DoubleCategoryStruct.unit A)).hom_inv_id]

/-- **Shulman's Lemma 3.12 for conjoints** (the lemma read in `D^{h·op}`, Definition 3.1 lines
598-602): the horizontal unit `U_A : A ⇸ A` is a conjoint of the identity `1_A`, with both squares
`ε' = η' = 1_{U_A} = U_{1_A}`. (C1') is `vcomp_unitSq_id_unitSq_id`; (C2') is
`hcompSq_unitSq_id_unitSq_id` with `r_{U_A} = l_{U_A}` and `l_{U_A}` then `l_{U_A}⁻¹ = 1`.
In `Mod(C)` this is `_A A_A` as the conjoint of `1_A` (`Cattrace.Bimod.baseChangeRight_id`). -/
def Conjoint.unit (A : D₀) : Conjoint (𝟙 A) where
  check := DoubleCategoryStruct.unit A
  ε' := unitSq (𝟙 A)
  η' := unitSq (𝟙 A)
  vcomp_eq := vcomp_unitSq_id_unitSq_id A _ _
  hcomp_eq := by
    rw [hcompSq_unitSq_id_unitSq_id, ← leftUnitor_unit_eq_rightUnitor_unit,
      (leftUnitor (DoubleCategoryStruct.unit A)).hom_inv_id]

end Cattrace.DoubleCategory
