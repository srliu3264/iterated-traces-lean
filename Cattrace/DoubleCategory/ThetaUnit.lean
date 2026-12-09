import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp

/-!
# The unit constraints are θ's (Shulman, Lemma 3.15)

DAG node `shulman_symmetric_3_15`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.15
(`thm:theta-unit`, statement lines 935-940, proof lines 942-960): for a companion `f̂` of `f : A → B`,
the canonical isomorphisms `θ_{f̂, U_A ⊙ f̂}` and `θ_{f̂, f̂ ⊙ U_B}` of Lemma 3.8, between `f̂` and the
composite companion structures of Lemma 3.13 on `U_A ⊙ f̂` (from the unit companion of `1_A`, Lemma
3.12) and on `f̂ ⊙ U_B`, are the inverse unit constraints `l_{f̂}⁻¹` and `r_{f̂}⁻¹` of the horizontal
bicategory — "bearing in mind our suppression of unit and associativity constraints, ... in actuality it
is the unit constraint" (lines 958-960). Horizontal composition is diagrammatic (`M ⊙ N` = `M` then `N`,
`def_double_category`), so Shulman's `θ_{f̂, f̂ ⊙ U_A}`, `θ_{f̂, U_B ⊙ f̂}` are the two below.

## The boundary of the composite structures

`Companion.comp (Companion.unit A) c` is a companion of `𝟙 A ≫ f` and `Companion.comp c (Companion.unit B)`
one of `f ≫ 𝟙 B` (`Cattrace.DoubleCategory.CompanionComp`), while `Companion.theta` compares two companions of
one and the same vertical 1-morphism. The transport `Companion.cast (h : f = g) : Companion f → Companion g`
below closes the gap without `Eq.rec`: the 1-cell is unchanged and each square is padded by an identity
square whose `vcomp` boundary witness re-types it (the module `Basic`'s "boundary transport", realized
as it realizes `Sq.cast`); its two equations follow from the vertical laws. It is a general fact about
companions, kept here until a home of its own is landed.

## The proofs (the node's step 13 (iii), the second route of the node)

By the uniqueness of θ (`Companion.thetaHom_unique`, Lemma 3.8) it suffices that `l_{f̂}⁻¹` satisfies (3.9)
for the pair `(f̂, U_A ⊙ f̂)`: the composite's `ε` is `(U_f ⊙ₘ ε_f)` then `l_{U_B}` once its first row
`U_{1_A} ⊙ₘ 1_{f̂} = 1` and the padding are removed (`compEps_unit_left`); then `η_f` then `l_{f̂}⁻¹ = l_{U_A}⁻¹`
then `(U_{1_A} ⊙ₘ η_f)` (the mate of the naturality of `l` at `η_f`), `(U_{1_A} ⊙ₘ η_f)` then `(U_f ⊙ₘ ε_f) =
U_f ⊙ₘ U_f` (interchange, (C1)), and `l_{U_A}⁻¹` then `(U_f ⊙ₘ U_f)` then `l_{U_B} = U_f` (the naturality of
`l` at `U_f`). Likewise `r_{f̂}⁻¹` satisfies (3.9) for `(f̂, f̂ ⊙ U_B)` with the composite's `ε = (ε_f ⊙ₘ 1_{U_B})`
then `l_{U_B}` (`compEps_unit_right`) and the naturality of `r` at `η_f`; it ends with `r_{U_A}⁻¹` then
`l_{U_A}` then `U_f = U_f`, which needs `l_{U_A} = r_{U_A}` (`leftUnitor_unit_eq_rightUnitor_unit`, the node
`lem_double_category_unitors_equal`, `Cattrace.DoubleCategory.UnitorsEqual`, still `sorry` there). The
theorems also depend, through `Companion.comp`, on `comp_hcomp_eq` of `CompanionComp` (`sorry` there).
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀] {A B : D₀}

namespace Companion

variable {f : A ⟶ B}

/-- The square `ε` of the composite structure on `U_A ⊙ f̂` (Lemma 3.13 from the unit companion of `1_A`
and `c`), transported to a companion of `f`: it is `(U_f ⊙ₘ ε_f)` then `l_{U_B}` (the node's step 2), its first
row `U_{1_A} ⊙ₘ 1_{f̂}` being the identity (`unitSq_id`, `hcompSq_id`) and the padding of `cast` a unit. -/
theorem compEps_unit_left (c : Companion f) :
    (((Companion.unit A).comp c).cast (Category.id_comp f)).ε =
      vcomp (hcompSq (unitSq f) c.ε) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id f)
        (Category.id_comp (𝟙 B)) := by
  show vcomp (vcomp (vcomp (hcompSq (unitSq (𝟙 A)) (idSq c.hat)) (hcompSq (unitSq f) c.ε) rfl
      (Category.id_comp (𝟙 B))) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id (𝟙 A ≫ f))
      (Category.id_comp (𝟙 B))) (idSq (DoubleCategoryStruct.unit B)) ((Category.comp_id (𝟙 A ≫ f)).trans (Category.id_comp f))
      (Category.comp_id (𝟙 B)) = _
  rw [unitSq_id, hcompSq_id,
    vcomp_assoc (vcomp (idSq (DoubleCategoryStruct.unit A ⊙ c.hat)) (hcompSq (unitSq f) c.ε) rfl (Category.id_comp (𝟙 B)))
      (leftUnitor (DoubleCategoryStruct.unit B)).hom (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id (𝟙 A ≫ f)) (Category.id_comp (𝟙 B))
      (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 B))
      ((Category.comp_id (𝟙 A ≫ f)).trans (Category.id_comp f)) (Category.comp_id (𝟙 B))
      ((Category.comp_id (𝟙 A ≫ f)).trans (Category.id_comp f)) (Category.comp_id (𝟙 B)),
    vcomp_id,
    vcomp_assoc (idSq (DoubleCategoryStruct.unit A ⊙ c.hat)) (hcompSq (unitSq f) c.ε) (leftUnitor (DoubleCategoryStruct.unit B)).hom rfl
      (Category.id_comp (𝟙 B)) (Category.comp_id f) (Category.id_comp (𝟙 B))
      ((Category.comp_id (𝟙 A ≫ f)).trans (Category.id_comp f)) (Category.comp_id (𝟙 B))
      (Category.id_comp f) (Category.id_comp (𝟙 B)),
    id_vcomp]

/-- The square `ε` of the composite structure on `f̂ ⊙ U_B` (Lemma 3.13 from `c` and the unit companion
of `1_B`), transported to a companion of `f`: it is `(ε_f ⊙ₘ 1_{U_B})` then `l_{U_B}` (the node's step 9), its
second row `U_{1_B} ⊙ₘ U_{1_B}` being the identity (`hcompSq_unitSq_id_unitSq_id`). -/
theorem compEps_unit_right (c : Companion f) :
    ((c.comp (Companion.unit B)).cast (Category.comp_id f)).ε =
      vcomp (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id f)
        (Category.id_comp (𝟙 B)) := by
  show vcomp (vcomp (vcomp (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (hcompSq (unitSq (𝟙 B)) (unitSq (𝟙 B)))
      rfl (Category.id_comp (𝟙 B))) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id (f ≫ 𝟙 B))
      (Category.id_comp (𝟙 B))) (idSq (DoubleCategoryStruct.unit B)) ((Category.comp_id (f ≫ 𝟙 B)).trans (Category.comp_id f))
      (Category.comp_id (𝟙 B)) = _
  rw [hcompSq_unitSq_id_unitSq_id,
    vcomp_assoc (vcomp (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (idSq (DoubleCategoryStruct.unit B ⊙ DoubleCategoryStruct.unit B)) rfl (Category.id_comp (𝟙 B)))
      (leftUnitor (DoubleCategoryStruct.unit B)).hom (idSq (DoubleCategoryStruct.unit B)) (Category.comp_id (f ≫ 𝟙 B)) (Category.id_comp (𝟙 B))
      (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 B))
      ((Category.comp_id (f ≫ 𝟙 B)).trans (Category.comp_id f)) (Category.comp_id (𝟙 B))
      ((Category.comp_id (f ≫ 𝟙 B)).trans (Category.comp_id f)) (Category.comp_id (𝟙 B)),
    vcomp_id,
    vcomp_assoc (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (idSq (DoubleCategoryStruct.unit B ⊙ DoubleCategoryStruct.unit B)) (leftUnitor (DoubleCategoryStruct.unit B)).hom rfl
      (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 B))
      ((Category.comp_id (f ≫ 𝟙 B)).trans (Category.comp_id f)) (Category.comp_id (𝟙 B))
      (Category.comp_id f) (Category.id_comp (𝟙 B)),
    id_vcomp]

/-- **Shulman, Lemma 3.15, left half** (`shulman_symmetric_3_15`, lines 935-960): `θ_{f̂, U_A ⊙ f̂} = l_{f̂}⁻¹`,
where `U_A ⊙ f̂` carries the composite companion structure of Lemma 3.13 from the unit companion of `1_A`
(Lemma 3.12) and `c`, read as a companion of `f` by `Companion.cast`. Proof by `thetaHom_unique`: `l_{f̂}⁻¹`
satisfies (3.9), `η_f` then `l_{f̂}⁻¹` then `ε_{U_A ⊙ f̂} = l_{U_A}⁻¹` then `(U_{1_A} ⊙ₘ η_f)` then `(U_f ⊙ₘ ε_f)` then
`l_{U_B}` (`compEps_unit_left`, the mate of `leftUnitor_naturality` at `η_f`) `= l_{U_A}⁻¹` then `(U_f ⊙ₘ U_f)` then
`l_{U_B}` (interchange, (C1), `unitSq_comp`) `= U_f` (`leftUnitor_naturality` at `U_f`) — the node's step 13 (iii). -/
theorem theta_unit_left (c : Companion f) :
    (theta c (((Companion.unit A).comp c).cast (Category.id_comp f))).hom = (leftUnitor c.hat).inv := by
  have h39 : vcomp (vcomp c.η (leftUnitor c.hat).inv (Category.id_comp (𝟙 A)) (Category.comp_id f))
      (((Companion.unit A).comp c).cast (Category.id_comp f)).ε (Category.id_comp f) (Category.comp_id f) =
      unitSq f := by
    rw [compEps_unit_left]
    have hl : vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (unitSq (𝟙 A)) c.η)
        (Category.id_comp (𝟙 A)) (Category.id_comp f) =
        vcomp c.η (leftUnitor c.hat).inv (Category.comp_id (𝟙 A)) (Category.comp_id f) :=
      (leftUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_eq_vcomp_inv (leftUnitor c.hat) (leftUnitor_naturality c.η)
    rw [← hl,
      vcomp_assoc (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (unitSq (𝟙 A)) c.η)
        (vcomp (hcompSq (unitSq f) c.ε) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id f)
          (Category.id_comp (𝟙 B)))
        (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp f) (Category.comp_id f)
        (Category.id_comp f) (Category.comp_id f) (Category.id_comp f) (Category.id_comp f),
      ← vcomp_assoc (hcompSq (unitSq (𝟙 A)) c.η) (hcompSq (unitSq f) c.ε) (leftUnitor (DoubleCategoryStruct.unit B)).hom
        (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (Category.id_comp (𝟙 B))
        (Category.comp_id f) (Category.comp_id f) (Category.id_comp f) (Category.comp_id f),
      ← hcompSq_vcomp (unitSq (𝟙 A)) c.η (unitSq f) c.ε (Category.id_comp f) (Category.id_comp f)
        (Category.comp_id f),
      c.vcomp_eq, ← unitSq_comp (Category.id_comp f), leftUnitor_naturality (unitSq f),
      (leftUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_hom_vcomp]
  exact (thetaHom_unique c _ _ h39).symm

/-- **Shulman, Lemma 3.15, right half** (`shulman_symmetric_3_15`, line 960, "The other case is dual",
written out as the node's steps 9-12 and 13 (iii)): `θ_{f̂, f̂ ⊙ U_B} = r_{f̂}⁻¹`, where `f̂ ⊙ U_B` carries the
composite companion structure of Lemma 3.13 from `c` and the unit companion of `1_B`, read as a companion of
`f` by `Companion.cast`. Proof by `thetaHom_unique`: `η_f` then `r_{f̂}⁻¹` then `ε_{f̂ ⊙ U_B} = r_{U_A}⁻¹` then
`(η_f ⊙ₘ U_f)` then `(ε_f ⊙ₘ 1_{U_B})` then `l_{U_B}` (`compEps_unit_right`, the mate of `rightUnitor_naturality`
at `η_f`) `= r_{U_A}⁻¹` then `(U_f ⊙ₘ U_f)` then `l_{U_B}` (interchange, (C1)) `= r_{U_A}⁻¹` then `l_{U_A}` then `U_f`
(`leftUnitor_naturality` at `U_f`) `= U_f` by `l_{U_A} = r_{U_A}` (`leftUnitor_unit_eq_rightUnitor_unit`). -/
theorem theta_unit_right (c : Companion f) :
    (theta c ((c.comp (Companion.unit B)).cast (Category.comp_id f))).hom = (rightUnitor c.hat).inv := by
  have h39 : vcomp (vcomp c.η (rightUnitor c.hat).inv (Category.id_comp (𝟙 A)) (Category.comp_id f))
      ((c.comp (Companion.unit B)).cast (Category.comp_id f)).ε (Category.id_comp f) (Category.comp_id f) =
      unitSq f := by
    rw [compEps_unit_right]
    have hr : vcomp (rightUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq c.η (unitSq f))
        (Category.id_comp (𝟙 A)) (Category.id_comp f) =
        vcomp c.η (rightUnitor c.hat).inv (Category.comp_id (𝟙 A)) (Category.comp_id f) :=
      (rightUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_eq_vcomp_inv (rightUnitor c.hat) (rightUnitor_naturality c.η)
    rw [← hr,
      vcomp_assoc (rightUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq c.η (unitSq f))
        (vcomp (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (leftUnitor (DoubleCategoryStruct.unit B)).hom (Category.comp_id f)
          (Category.id_comp (𝟙 B)))
        (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp f) (Category.comp_id f)
        (Category.id_comp f) (Category.comp_id f) (Category.id_comp f) (Category.id_comp f),
      ← vcomp_assoc (hcompSq c.η (unitSq f)) (hcompSq c.ε (idSq (DoubleCategoryStruct.unit B))) (leftUnitor (DoubleCategoryStruct.unit B)).hom
        (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (Category.id_comp (𝟙 B))
        (Category.comp_id f) (Category.comp_id f) (Category.id_comp f) (Category.comp_id f),
      ← hcompSq_vcomp c.η (unitSq f) c.ε (idSq (DoubleCategoryStruct.unit B)) (Category.id_comp f) (Category.comp_id f)
        (Category.comp_id f),
      c.vcomp_eq, vcomp_id, leftUnitor_naturality (unitSq f), leftUnitor_unit_eq_rightUnitor_unit A,
      (rightUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_hom_vcomp]
  exact (thetaHom_unique c _ _ h39).symm

end Companion

end Cattrace.DoubleCategory
