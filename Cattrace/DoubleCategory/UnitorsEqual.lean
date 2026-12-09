import Cattrace.DoubleCategory.Basic
import Cattrace.DoubleCategory.Horizontal

/-!
# The two unitors of the horizontal unit agree

DAG node `lem_double_category_unitors_equal`: in a (pseudo) double category, for every object `A`
the left and right unitors of the horizontal unit `U_A` agree as globular squares `U_A ⊙ U_A → U_A`,
`l_{U_A} = r_{U_A}`. This is the double category form of `CategoryTheory.Bicategory.unitors_equal`
(`Mathlib/CategoryTheory/Bicategory/Basic.lean` lines 451-454; Kelly, *On MacLane's conditions for
coherence of natural associativities, commutativities, etc.*, J. Algebra 1 (1964)), which it is in
the horizontal bicategory `H(D)` (node `def_horizontal_bicategory`). It is not an axiom of Shulman's
Definition 2.1 (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`
lines 140-167); it follows from the pentagon, the triangle and the naturality of `a`, `l`, `r`.
Shulman uses it in Lemma 3.12 (lines 821-827, node `shulman_symmetric_3_12`, module
`Cattrace.DoubleCategory.CompanionUnit`), where "(3.2) is evident" for `U_A` as a companion of `1_A`
rests on it.

The proof is `Bicategory.unitors_equal` in the horizontal bicategory `H(D)`
(`Cattrace.DoubleCategory.Horizontal`, G1's node `def_horizontal_bicategory`), at the 0-cell
`Horizontal.mk A`, read back as globular squares through `Horizontal.leftUnitor_def` and
`Horizontal.rightUnitor_def`; the docstring of the theorem also gives Kelly's direct argument from
the axioms of `Cattrace.DoubleCategory.Basic`, the proof Mathlib's lemma itself follows.

Conventions are those of `Cattrace.DoubleCategory.Basic`: `gcomp` is the vertical composite of
globular squares, `α ⊙ₘ β` the horizontal composite of squares, `unit A = U_A`, `unitSq f = U_f`,
`idSq M = 1_M`.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- **The two unitors of the horizontal unit agree**, `l_{U_A} = r_{U_A}` as globular squares
`U_A ⊙ U_A → U_A`: the double category form of `CategoryTheory.Bicategory.unitors_equal`
(`Mathlib/CategoryTheory/Bicategory/Basic.lean`, `unitors_equal`, after Kelly, *On MacLane's
conditions for coherence*, 1964), which it is in the horizontal bicategory `H(D)` (node
`def_horizontal_bicategory`). Used by Shulman's Lemma 3.12 (`smbicat.tex` lines 821-827), where
(3.2) for `U_A` as a companion of `1_A` reduces to it (node `shulman_symmetric_3_12`, proof step 1).

**Proof.** In the horizontal bicategory `H(D)` (`Cattrace.DoubleCategory.Horizontal`), whose
2-cells are the globular squares and whose unitors are `l` and `r` (`Horizontal.leftUnitor_def`,
`Horizontal.rightUnitor_def`), this is `Bicategory.unitors_equal` at the 0-cell `Horizontal.mk A`.
∎

**The direct argument** (Mathlib's proof of `unitors_equal`, over the globular squares on `A`; write
`U = U_A`, `gcomp` for the vertical composite of globular squares, `U ◁ θ = 1_U ⊙ₘ θ`,
`θ ▷ U = θ ⊙ₘ 1_U`, `a`, `l`, `r` for the constraints of `Cattrace.DoubleCategory`; vertical
composition of globular squares is associative and unital by `vcomp_assoc`, `vcomp_id`, `id_vcomp`,
`⊙ₘ` is functorial by `hcompSq_id`, `hcompSq_vcomp`, and `U_{1_A} = 1_U` by `unitSq_id`):

(i) `U ◁ −` is faithful on globular squares `θ : M → N` of `A ⇸ B`: `leftUnitor_naturality` at `θ`
reads `gcomp (U ◁ θ) l_N = gcomp l_M θ`, and `l_M` is invertible, so `U ◁ θ` determines `θ`.
Likewise `− ▷ U` is faithful, by `rightUnitor_naturality`.

(ii) `l_f ▷ g = gcomp a_{U,f,g} l_{f ⊙ g}` for `f : A ⇸ B`, `g : B ⇸ C` (Mathlib
`leftUnitor_whiskerRight`): by (i) it suffices after applying `U ◁ −` and precomposing with the
invertible squares `a_{U,U,f ⊙ g}` and `a_{U,U,f} ▷ g`. The right side becomes, by the pentagon for
`(U, U, f, g)` and the triangle for `(U, f ⊙ g)`
(`gcomp a_{U,U,f⊙g} (U ◁ l_{f⊙g}) = r_U ▷ (f ⊙ g)`),
`gcomp a_{U⊙U,f,g} (r_U ▷ (f ⊙ g))`. The left side becomes, by the naturality of `a` in its middle
variable at `l_f`, the functoriality of `− ▷ g`, the triangle for `(U, f)`
(`gcomp a_{U,U,f} (U ◁ l_f) = r_U ▷ f`) and the naturality of `a` in its first variable at `r_U`,
the same square.

(iii) `f ◁ r_g = gcomp a_{f,g,U}⁻¹ r_{f ⊙ g}` (Mathlib `whiskerLeft_rightUnitor`): the mirror image
of (ii), with `− ▷ U` faithful, the inverse pentagon, the triangle in the form
`gcomp (r_f ▷ g) ... ` and the naturality of `a` in its middle and last variables.

(iv) `l_U = r_U`: by (i) it suffices that `U ◁ l_U = U ◁ r_U`, and for that it suffices after
precomposing with the invertible `a_{U,U,U}` and postcomposing with the invertible `r_U`. On the
left, `gcomp a_{U,U,U} (U ◁ l_U) = r_U ▷ U` by the triangle for `(U, U)`, and
`gcomp (r_U ▷ U) r_U = gcomp r_{U ⊙ U} r_U` by `rightUnitor_naturality` at `r_U` (with
`unitSq_id`). On the right, `gcomp a_{U,U,U} (U ◁ r_U) = r_{U ⊙ U}` by (iii) at `f = g = U`. Both
sides are `gcomp r_{U ⊙ U} r_U`. ∎ -/
theorem leftUnitor_unit_eq_rightUnitor_unit (A : D₀) :
    (leftUnitor (unit A)).hom = (rightUnitor (unit A)).hom := by
  have h := Bicategory.unitors_equal (a := Horizontal.mk A)
  rw [Horizontal.leftUnitor_def, Horizontal.rightUnitor_def] at h
  exact h

end Cattrace.DoubleCategory
