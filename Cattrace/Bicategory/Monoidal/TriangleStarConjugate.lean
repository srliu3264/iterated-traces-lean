import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The triangle 2-cells `△*` as conjugates: their explicit composites

DAG node `lem_triangle_star_conjugate`. Let `A` be a 2-dualizable 0-cell of a monoidal bicategory with
chosen data `d : Cattrace.TwoDualizableData A` (Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, Definitions 6.4 and 6.16), with the triangle 2-cells `△_A = d.triangle : U_A ≅ T_A`,
`△_{A*} = d.triangleDual : U_{A*} ≅ T'_{A*}`, and the dual pairs `adj_T = d.triangleAdjunction : T_A ⊣ T*_A`,
`adj'_T = d.triangleAdjunctionDual : T'_{A*} ⊣ T*'_{A*}` of `lem_triangle_dual_pair`
(`Cattrace.Bicategory.Monoidal.TriangleAdjunction`), with units `η_T, η'_T` and counits `ε_T, ε'_T`.

`Cattrace.Bicategory.Monoidal.TriangleStar` (DAG node `def_triangle_star`) *defines* the four 2-cells of
Figure `fig:dual_triangle_2` (`iterated_traces.tex` line 1219; PDF Figure 6.23) and their mirrors as
conjugates (Mathlib `CategoryTheory.Bicategory.conjugateEquiv`):
`△*_A = d.triangleStar := conjugateEquiv (Adjunction.id A) adj_T △_A⁻¹`,
`(△*_A)⁻¹ = d.triangleStarInv := conjugateEquiv adj_T (Adjunction.id A) △_A`, and likewise
`d.triangleStarDual`, `d.triangleStarDualInv` on `A*`. The node's claim (i)-(ii') is that these
conjugates are the explicit composites the figure draws:

* (i) `△*_A = η_T ; (△_A⁻¹ ▷ T*_A) ; l_{T*_A}` (`triangleStar_eq_conjugate`),
* (ii) `(△*_A)⁻¹ = r⁻¹_{T*_A} ; (T*_A ◁ △_A) ; ε_T` (`triangleStarInv_eq_conjugate`),
* (i') `△*_{A*} = η'_T ; (△_{A*}⁻¹ ▷ T*'_{A*}) ; l_{T*'_{A*}}` (`triangleStarDual_eq_conjugate`),
* (ii') `(△*_{A*})⁻¹ = r⁻¹_{T*'_{A*}} ; (T*'_{A*} ◁ △_{A*}) ; ε'_T` (`triangleStarDualInv_eq_conjugate`).

Since the definitions are the conjugates, each equality is stated with the defined 2-cell on the left
and the explicit composite on the right (the names are the node's proposal). The unit `η_T` and counit
`ε_T` are those of `adj_T`; their own unwinding into `c_L⁻¹, η_C, u_a, η_E, u_R` and
`u_L⁻¹, ε_C, c_a, ε_E, c_R` (the node's steps 1, 3, 5, 6) is `triangleAdjunction_unit_eq`,
`triangleAdjunction_counit_eq` and the `Dual` versions in `TriangleAdjunction`, and is not repeated here.
All four are proved: (ii), (ii') are Mathlib's `conjugateEquiv_adjunction_id` (the node's step 7); (i), (i')
are its twin with the identity dual pair on the left, `conjugateEquiv_id_adjunction` below (the node's
step 4), which Mathlib (v4.35.0) does not have and which is proved as Mathlib proves the twin. Nothing is
`sorry`.

## Main declarations

* `CategoryTheory.Bicategory.conjugateEquiv_id_adjunction (adj : l ⊣ r) (α : l ⟶ 𝟙 c) :
  conjugateEquiv (Adjunction.id c) adj α = adj.unit ≫ α ▷ r ≫ (λ_ r).hom` — the conjugate of a 2-cell
  from the left adjoint to the unit 1-cell (DAG node `mathlib_conjugate_equiv`, case (ii)), a general
  lemma placed beside Mathlib's `conjugateEquiv_adjunction_id`.
* `Cattrace.TwoDualizableData.triangleStar_eq_conjugate`, `triangleStarInv_eq_conjugate`,
  `triangleStarDual_eq_conjugate`, `triangleStarDualInv_eq_conjugate` — (i), (ii), (i'), (ii').
* `triangleStar_def`, `triangleStarInv_def`, `triangleStarDual_def`, `triangleStarDualInv_def` — the
  defining conjugate forms, by `rfl`, so that both forms of the node's statement are available as
  rewrite rules.

## Placement

The DAG node proposed `Cattrace/Paper/TriangleStarConjugate.lean`; the module is placed beside the
definition it is about, under `Cattrace/Bicategory/Monoidal/`, where `dag/README.md` § Modules puts
dualizable 0-cells of monoidal bicategories (it is a lemma about `def_triangle_star`'s declarations, not a
notion of the paper's own).

Conventions as in `Cattrace.Bicategory.Monoidal.TriangleAdjunction`: composition is diagrammatic
(`f ≫ g` = "`f` then `g`", the paper's `f ⊙ g`); `λ_`, `ρ_` are the unitors of `B`; `◁`, `▷` its whiskerings.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {c : B} {l r : c ⟶ c}

/-- The conjugate of a 2-cell `α : l ⟶ 𝟙 c` from the left adjoint of a dual pair `adj : l ⊣ r` to the
unit 1-cell, under the identity dual pair `𝟙 c ⊣ 𝟙 c` (`Adjunction.id c`) and `adj`, is
`η ; (α ▷ r) ; l_r : 𝟙 c ⟶ l ≫ r ⟶ 𝟙 c ≫ r ⟶ r` (DAG node `mathlib_conjugate_equiv`, case (ii);
`lem_triangle_star_conjugate`, step 4): the twin of Mathlib's `conjugateEquiv_adjunction_id`, with the
identity dual pair on the other side.

**Proof.** By `conjugateEquiv_apply'`, the conjugate is
`(ρ_ (𝟙 c)).inv ≫ 𝟙 c ◁ adj.unit ≫ 𝟙 c ◁ α ▷ r ≫ (α_ _ _ _).inv ≫ (ρ_ (𝟙 c)).hom ▷ r ≫ (λ_ r).hom`, the
counit of `Adjunction.id c` being `(ρ_ (𝟙 c)).hom`; by naturality of the unitors, `l_{𝟙} = r_{𝟙}` on the
unit 1-cell and the coherence theorem for bicategories, the structural cells reduce to `(λ_ r).hom` after
`adj.unit ≫ α ▷ r` (the `bicategory` tactic). -/
theorem conjugateEquiv_id_adjunction (adj : l ⊣ r) (α : l ⟶ 𝟙 c) :
    conjugateEquiv (Adjunction.id c) adj α = adj.unit ≫ α ▷ r ≫ (λ_ r).hom := by
  rw [conjugateEquiv_apply, mateEquiv_apply']
  dsimp [Adjunction.id]
  bicategory

end CategoryTheory.Bicategory

namespace Cattrace.TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

section Lower

/-- The defining form of `△*_A`: the conjugate of `△_A⁻¹` under `U_A ⊣ U_A` and `adj_T`
(`def_triangle_star` (1)). -/
theorem triangleStar_def :
    d.triangleStar = conjugateEquiv (Adjunction.id A) d.triangleAdjunction d.triangle.inv :=
  rfl

/-- The defining form of `(△*_A)⁻¹`: the conjugate of `△_A` under `adj_T` and `U_A ⊣ U_A`
(`def_triangle_star` (2)). -/
theorem triangleStarInv_def :
    d.triangleStarInv = conjugateEquiv d.triangleAdjunction (Adjunction.id A) d.triangle.hom :=
  rfl

/-- (i) of DAG node `lem_triangle_star_conjugate`: `△*_A = η_T ; (△_A⁻¹ ▷ T*_A) ; l_{T*_A}` as 2-cells
`U_A ⟶ T_A ≫ T*_A ⟶ U_A ≫ T*_A ⟶ T*_A`, where `η_T = d.triangleAdjunction.unit` is the unit of the dual
pair `adj_T : T_A ⊣ T*_A` of `lem_triangle_dual_pair`. This is Figure `fig:dual_triangle_2`, left half
(`II-dual_triangle.tex`, the dashed arrow `△*`): `η_T` is the figure's `I_C` and `C_E` with the
suppressed unit 1-cells created by `c_L⁻¹, u_a, u_R` (`triangleAdjunction_unit_eq`, the node's step 1),
then `△_A⁻¹` on the first five factors, then the unitor.

**Proof** (step 4): `△*_A` is by definition `conjugateEquiv (Adjunction.id A) adj_T △_A⁻¹`, and
`conjugateEquiv_id_adjunction` gives `adj_T.unit ≫ △_A⁻¹ ▷ T*_A ≫ (λ_ T*_A).hom`. -/
theorem triangleStar_eq_conjugate :
    d.triangleStar = d.triangleAdjunction.unit ≫ d.triangle.inv ▷ d.TStar ≫ (λ_ d.TStar).hom :=
  conjugateEquiv_id_adjunction d.triangleAdjunction d.triangle.inv

/-- (ii) of DAG node `lem_triangle_star_conjugate`: `(△*_A)⁻¹ = r⁻¹_{T*_A} ; (T*_A ◁ △_A) ; ε_T` as
2-cells `T*_A ⟶ T*_A ≫ U_A ⟶ T*_A ≫ T_A ⟶ U_A`, where `ε_T = d.triangleAdjunction.counit`. This is Figure
`fig:dual_triangle_2`, right half (`II-dual_triangle_1.tex`, the dashed arrow `(△*)⁻¹`): `△_A` on the
strand `A` leaving `E*`, then `ε_T`, the figure's `P_C` and `L_E` with the suppressed unit 1-cells
destroyed by `u_L⁻¹, c_a, c_R` (`triangleAdjunction_counit_eq`, the node's step 5).

**Proof** (step 7): `(△*_A)⁻¹` is by definition `conjugateEquiv adj_T (Adjunction.id A) △_A`, and
Mathlib's `conjugateEquiv_adjunction_id` gives `(ρ_ T*_A).inv ≫ T*_A ◁ △_A ≫ adj_T.counit`. -/
theorem triangleStarInv_eq_conjugate :
    d.triangleStarInv =
      (ρ_ d.TStar).inv ≫ d.TStar ◁ d.triangle.hom ≫ d.triangleAdjunction.counit :=
  conjugateEquiv_adjunction_id d.triangleAdjunction d.triangle.hom

end Lower

section Upper

/-- The defining form of `△*_{A*}`: the conjugate of `△_{A*}⁻¹` under `U_{A*} ⊣ U_{A*}` and `adj'_T`
(`def_triangle_star` (3)). -/
theorem triangleStarDual_def :
    d.triangleStarDual =
      conjugateEquiv (Adjunction.id d.dual) d.triangleAdjunctionDual d.triangleDual.inv :=
  rfl

/-- The defining form of `(△*_{A*})⁻¹`: the conjugate of `△_{A*}` under `adj'_T` and `U_{A*} ⊣ U_{A*}`
(`def_triangle_star` (4)). -/
theorem triangleStarDualInv_def :
    d.triangleStarDualInv =
      conjugateEquiv d.triangleAdjunctionDual (Adjunction.id d.dual) d.triangleDual.hom :=
  rfl

/-- (i') of DAG node `lem_triangle_star_conjugate`, the mirror of (i) on `A*`:
`△*_{A*} = η'_T ; (△_{A*}⁻¹ ▷ T*'_{A*}) ; l_{T*'_{A*}}`, where `η'_T = d.triangleAdjunctionDual.unit` is the
unit of `adj'_T : T'_{A*} ⊣ T*'_{A*}` (unwound by `triangleAdjunctionDual_unit_eq`, the node's step 3; the
paper draws no figure for this side).

**Proof** (step 4): by definition and `conjugateEquiv_id_adjunction`. -/
theorem triangleStarDual_eq_conjugate :
    d.triangleStarDual =
      d.triangleAdjunctionDual.unit ≫ d.triangleDual.inv ▷ d.TStarDual ≫ (λ_ d.TStarDual).hom :=
  conjugateEquiv_id_adjunction d.triangleAdjunctionDual d.triangleDual.inv

/-- (ii') of DAG node `lem_triangle_star_conjugate`, the mirror of (ii) on `A*`:
`(△*_{A*})⁻¹ = r⁻¹_{T*'_{A*}} ; (T*'_{A*} ◁ △_{A*}) ; ε'_T`, where `ε'_T = d.triangleAdjunctionDual.counit`
(unwound by `triangleAdjunctionDual_counit_eq`, the node's step 6).

**Proof** (step 7): by definition and Mathlib's `conjugateEquiv_adjunction_id`. -/
theorem triangleStarDualInv_eq_conjugate :
    d.triangleStarDualInv =
      (ρ_ d.TStarDual).inv ≫ d.TStarDual ◁ d.triangleDual.hom ≫ d.triangleAdjunctionDual.counit :=
  conjugateEquiv_adjunction_id d.triangleAdjunctionDual d.triangleDual.hom

end Upper

end Cattrace.TwoDualizableData
