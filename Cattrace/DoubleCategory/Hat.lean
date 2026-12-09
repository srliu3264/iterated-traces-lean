import Cattrace.DoubleCategory.HatChangeOfCompanions
import Cattrace.DoubleCategory.HatComp
import Cattrace.DoubleCategory.HorizontalMap
import Cattrace.DoubleCategory.Fibrant
import Cattrace.DoubleCategory.TransformationIso
import Cattrace.DoubleCategory.ConjointOfIso
import Cattrace.DoubleCategory.CompanionAdjunction
import Cattrace.DoubleCategory.ConjointTheta
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.ThetaHComp
import Cattrace.DoubleCategory.ThetaUnit
import Cattrace.DoubleCategory.ThetaAssoc
import Cattrace.DoubleCategory.HatCellKit
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The hat of an invertible transformation: `α̂ : H(F) ⇒ H(G)`

DAG node `shulman_symmetric_4_6`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Theorem 4.6
(`thm:h-locfr`, statement lines 1337-1347, the note on `Dbl(D, E)` as a bicategory line 1349, proof
lines 1352-1488: the oplax 2-cell (eq:oplax-2cell) lines 1357-1366, the conjunctional equations
lines 1384-1398, functoriality lines 1400-1428, the isomorphism case lines 1430-1487 with the inverse
composite lines 1466-1474, whose printed label `α̌_A` is a misprint for `α̂_B`), stated — as the node
does, on the G4 lead's decision of 2026-11-12 — for INVERTIBLE transformations: the form the targets
use. Shulman's general oplax/lax/conjunctional form is the node's REMARK and is not formalized.

Let `D` be a double category, `E` a fibrant double category with chosen companions and conjoints
(`Cattrace.DoubleCategory.Fibrant`), `F, G : D → E` double functors and `α : F ⇒ G` an invertible
transformation. Then: (i) THE HAT `α̂ : H(F) ⇒ H(G)` is a pseudonatural transformation (Mathlib
`Pseudofunctor.StrongTrans`) between the pseudofunctors `H(F), H(G)` of `Cattrace.DoubleCategory.HorizontalMap`
(Theorem 4.1), with components the chosen companions `α̂_A` of the `α_A` and naturality isomorphisms the
hat cells `α̂_M = l⁻¹` then `(η_{α_A} ⊙ α_M ⊙ ε_{α_B})` then `r` (Shulman's (eq:oplax-2cell)), whose
inverses are built from the squares of Lemma 3.20; (ii) THE CHECK `α̌ : H(G) ⇒ H(F)`, the hat of `α⁻¹`
in the companion structures that the chosen conjoints `α̌_A` carry as companions of `α_A⁻¹` (the dual
of Lemma 3.20, `Conjoint.companionOfIso`); (iii) THE ADJOINT EQUIVALENCE `(α̂, α̌, u, c)`, a
pseudonatural adjoint equivalence (`Cattrace.Pseudofunctor.AdjEquiv`), its unit and counit the
invertible modifications with components the units and counits of the adjoint equivalences
`α̂_A ⊣ α̌_A` of Lemma 3.21 (`Companion.adjEquiv`); (iv) FUNCTORIALITY: the invertible modifications
`m^{α,β} : (β ∘ α)^ ≅ α̂ ⊙ β̂` and `i^F : (1_F)^ ≅ 1_{H(F)}` with components the canonical `θ`'s of
Lemma 3.8 (between the chosen companion of `β_A ∘ α_A` and the composite structure of Lemma 3.13,
between the chosen companion of `1_{F A}` and the unit structure of Lemma 3.12), satisfying the three
pseudofunctor axioms.

## Conventions

* An **invertible transformation** is an isomorphism `e : F ≅ G` of the category `DoubleFunctor D₀ E₀`
  of `Cattrace.DoubleCategory.Transformation` (Shulman, line 348; built from invertible components and
  squares by `Transformation.isoOfComponents`, node `lem_double_transformation_iso_of_components`):
  `α = e.hom`, `α⁻¹ = e.inv`, `α_A⁻¹ = e.inv.app A`, `α_M⁻¹ = e.inv.sq M` (`sq_hom_inv_id`, `sq_inv_hom_id`).
* Composition is diagrammatic (`M ⊙ N`, `α ⊙ₘ β`, `vcomp α β hf hg` as in `Cattrace.DoubleCategory.Basic`);
  2-cells of `H(E)` are globular squares (`Cattrace.DoubleCategory.Horizontal`); Mathlib's directions
  throughout: `naturality M : H(F)(M) ≫ α̂_B ≅ α̂_A ≫ H(G)(M)`, `mapId = F_U⁻¹`, `mapComp = F_⊙⁻¹`
  (`Horizontal.map`).
* The hat cell is `Transformation.hatCell α c M` of `Cattrace.DoubleCategory.HatChangeOfCompanions`,
  for ANY family `c` of companion structures on the components of ANY transformation `α`; the hat
  `hatOf e c` is built from it for an invertible `e` and any such family, `hat e` with the chosen
  companions, `check e` with the structures `c20` on the chosen conjoints.
* The bicategory of pseudofunctors `H(D) → H(E)` is Mathlib's scoped instance
  `Pseudofunctor.StrongTrans.instBicategory` (`open scoped Pseudofunctor.StrongTrans`): `≫` of
  strong transformations is `StrongTrans.vcomp`, their hom-categories have the modifications as
  morphisms (`Pseudofunctor.StrongTrans.Hom`), and an invertible modification is an isomorphism there
  (`Pseudofunctor.StrongTrans.isoMk`).

## What is stated, what is proved, what is left as a named `sorry`

Every definition's data is complete; every proof obligation is a named theorem whose docstring carries
the node's step. The eight definitions: `hatCellInv`, `hatOf`, `hat`, `c20`, `check`,
`hatUnit`/`hatCounit` (through `hatUnitApp`, `hatCounitApp`), `hatAdjEquiv`, `hatComp`/`hatId`
(through `hatCompApp`, `hatIdApp`). Proved (stage 3, G3, 2026-11-12): `hatCell_hatCellInv`,
`hatCellInv_hatCell` (step 15); `hatCell_naturality_naturality`, `hatCell_naturality_id`,
`hatCell_naturality_comp` (steps 2-4, stated for an arbitrary transformation — Shulman's oplax form);
`hatUnit_naturality`, `hatCounit_naturality` (steps 6-7, (CT1), (CT2)); `hatAdjEquiv_left_triangle`
(step 16); `hatComp_naturality`, `hatId_naturality` (steps 10-11); `hatComp_id_left`,
`hatComp_id_right` (step 14) — so `hat`, `check`, `hatAdjEquiv`, `hatComp`, `hatId` are `sorry`-free.
`hatComp_assoc` (steps 12-13) is proved from `Companion.thetaHom_assoc` of
`Cattrace.DoubleCategory.ThetaAssoc` (the node `lem_theta_assoc_associator`: the associator of `⊙` is
the `θ` between the two iterated composite structures of Lemma 3.13), by the θ-chain of the unit laws.
The module has no `sorry`.

## LEAN SHAPE (for the users `shulman_symmetric_5_1`, `lem_hat_coherence`, `shulman_symmetric_4_8`-`4_10`)

The chosen companions of `(f ≫ g) ≫ h` and of `f ≫ (g ≫ h)` are different terms, so
`hat ((e ≪≫ e') ≪≫ e'')` and `hat (e ≪≫ (e' ≪≫ e''))` have different components and the associativity
and unit axioms of (iv) carry an `eqToHom` of the source equation (`Iso.trans_assoc`, `Iso.refl_trans`,
`Iso.trans_refl`): they are stated in exactly the shape that Mathlib's `pseudofunctorOfIsLocallyDiscrete`
asks for (`Mathlib/CategoryTheory/Bicategory/Functor/LocallyDiscrete.lean`), so that the pseudofunctor
from the locally discrete groupoid of invertible transformations (the node's "equivalently") is one
application of that constructor once its source is set up; it is not stated here. The node's
"the same chosen companion" (steps 12-13) holds modulo that cast.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {F G K L : DoubleFunctor D₀ E₀}

/-! ### (i) The oplax axioms of the hat cell, for an arbitrary transformation -/

section OplaxAxioms

variable (α : Transformation F G) (c : ∀ A, Companion (α.app A))

/-- (i), naturality in 2-cells (Shulman's (eq:laxtransf-nat), "follows directly from Definition 2.8";
the node's step 2), for an arbitrary transformation `α` and any family `c` of companion structures on
its components: for a globular square `x : M → N` of `D`,
`(F x ⊙ₘ 1_{ĉ_B})` then `α̂_N = α̂_M` then `(1_{ĉ_A} ⊙ₘ G x)` — Mathlib's `StrongTrans.naturality_naturality`
with `H(F)(x) = F.mapG x`.

**Proof.** `(1_U ⊙ₘ F x ⊙ₘ 1_{ĉ_B})` then `(η_{α_A} ⊙ₘ α_N ⊙ₘ ε_{α_B}) = η_{α_A} ⊙ₘ (F x` then `α_N) ⊙ₘ ε_{α_B}`
(interchange law) `= η_{α_A} ⊙ₘ (α_M` then `G x) ⊙ₘ ε_{α_B}` (naturality of `α₁ : F₁ → G₁` at `x`,
`Transformation.sq_naturality`) `= (η_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B})` then `(1_{ĉ_A} ⊙ₘ G x ⊙ₘ 1_U)`; the unitors
`l`, `r` are natural in globular squares, so the conjugated forms agree. -/
theorem hatCell_naturality_naturality {A B : D₀} {M N : Hor A B} (x : Sq (𝟙 A) (𝟙 B) M N) :
    gcomp (hcompSq (F.mapG x) (idSq (c B).hat)) (α.hatCell c N) =
      gcomp (α.hatCell c M) (hcompSq (idSq (c A).hat) (G.mapG x)) := by
  -- the interchange law on both sides, then (T1)-free naturality of `α₁` (`sq_naturality'`)
  have h1 := hcompSq_vcomp (idSq (unit (F.obj A))) (hcompSq (F.mapG x) (idSq (c B).hat)) (c A).η
    (hcompSq (α.sq N) (c B).ε) (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A))
    (Category.id_comp (𝟙 (G.obj B)))
  rw [id_vcomp, ← hcompSq_vcomp (F.mapG x) (idSq (c B).hat) (α.sq N) (c B).ε
    (Category.id_comp (α.app A)) (Category.id_comp (α.app B)) (Category.id_comp (𝟙 (G.obj B))),
    id_vcomp] at h1
  have h2 := hcompSq_vcomp (c A).η (hcompSq (α.sq M) (c B).ε) (idSq (c A).hat)
    (hcompSq (G.mapG x) (idSq (unit (G.obj B)))) (Category.comp_id (𝟙 (F.obj A)))
    (Category.comp_id (α.app A)) (Category.comp_id (𝟙 (G.obj B)))
  rw [vcomp_id, ← hcompSq_vcomp (α.sq M) (c B).ε (G.mapG x) (idSq (unit (G.obj B)))
    (Category.comp_id (α.app A)) (Category.comp_id (α.app B)) (Category.comp_id (𝟙 (G.obj B))),
    vcomp_id] at h2
  have hn : DoubleCategoryStruct.vcomp (F.mapG x) (α.sq N) (Category.id_comp (α.app A))
      (Category.id_comp (α.app B)) =
      DoubleCategoryStruct.vcomp (α.sq M) (G.mapG x) (Category.comp_id (α.app A))
        (Category.comp_id (α.app B)) :=
    α.sq_naturality' x (F.map_id A) (F.map_id B) (G.map_id A) (G.map_id B) _ _ _ _
  have key : DoubleCategoryStruct.vcomp (hcompSq (idSq (unit (F.obj A))) (hcompSq (F.mapG x) (idSq (c B).hat)))
      (hcompSq (c A).η (hcompSq (α.sq N) (c B).ε)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (𝟙 (G.obj B))) =
      DoubleCategoryStruct.vcomp (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε))
        (hcompSq (idSq (c A).hat) (hcompSq (G.mapG x) (idSq (unit (G.obj B)))))
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B))) := by
    rw [← h1, ← h2, hn]
  -- the unitors around the middle squares: naturality of `l` and `r` in `H(E)`
  have fin : ∀ (m n : (⟨F.obj A⟩ : Horizontal E₀) ⟶ ⟨F.obj B⟩)
      (ha : (⟨F.obj A⟩ : Horizontal E₀) ⟶ ⟨G.obj A⟩) (hb : (⟨F.obj B⟩ : Horizontal E₀) ⟶ ⟨G.obj B⟩)
      (m' n' : (⟨G.obj A⟩ : Horizontal E₀) ⟶ ⟨G.obj B⟩) (x : m ⟶ n) (x' : m' ⟶ n')
      (p : 𝟙 _ ≫ (m ≫ hb) ⟶ ha ≫ (m' ≫ 𝟙 _)) (q : 𝟙 _ ≫ (n ≫ hb) ⟶ ha ≫ (n' ≫ 𝟙 _)),
      𝟙 _ ◁ (x ▷ hb) ≫ q = p ≫ ha ◁ (x' ▷ 𝟙 _) →
      x ▷ hb ≫ (λ_ (n ≫ hb)).inv ≫ q ≫ ha ◁ (ρ_ n').hom =
        (λ_ (m ≫ hb)).inv ≫ p ≫ ha ◁ (ρ_ m').hom ≫ ha ◁ x' := by
    intro m n ha hb m' n' x x' p q hk
    conv_lhs => rw [← Category.assoc, Bicategory.leftUnitor_inv_naturality, Category.assoc,
      reassoc_of% hk, ← Bicategory.whiskerLeft_comp, Bicategory.rightUnitor_naturality,
      Bicategory.whiskerLeft_comp]
  unfold Transformation.hatCell
  simp only [gcomp_assoc]
  exact fin (F.mapHor M) (F.mapHor N) (c A).hat (c B).hat (G.mapHor M) (G.mapHor N) (F.mapG x)
    (G.mapG x) (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε))
    (hcompSq (c A).η (hcompSq (α.sq N) (c B).ε)) key

/-- (i), the unit axiom (the first equation of Shulman's (eq:laxtransf-ax); the node's step 3), for an
arbitrary transformation `α` and any family `c`: `α̂_{U_A}` then `(1_{ĉ_A} ⊙ₘ G_U⁻¹) = (F_U⁻¹ ⊙ₘ 1_{ĉ_A})` then
`l_{ĉ_A}` then `r_{ĉ_A}⁻¹` — Mathlib's `StrongTrans.naturality_id` with `mapId = F_U⁻¹`, `G_U⁻¹`
(`Horizontal.map_mapId_hom`).

**Proof.** Equivalently `(F_U ⊙ₘ 1_{ĉ_A})` then `α̂_{U_A} = (l` then `r⁻¹)` then `(1_{ĉ_A} ⊙ₘ G_U)`. The left side is
`η_{α_A} ⊙ₘ (F_U` then `α_{U_A}) ⊙ₘ ε_{α_A}` up to unitors (interchange) `= η_{α_A} ⊙ₘ (U_{α_A}` then `G_U) ⊙ₘ ε_{α_A}`
by (T2) of `α` (`Transformation.sq_unit`) `= (η_{α_A} ⊙ₘ U_{α_A} ⊙ₘ ε_{α_A})` then `(1_{ĉ_A} ⊙ₘ G_U ⊙ₘ 1_U)`
(interchange). `U_{α_A} ⊙ₘ ε_{α_A}` is `ε_{α_A}` up to `l` (`leftUnitor_naturality` at the square `ε_{α_A}`),
and `η_{α_A} ⊙ₘ ε_{α_A} = l_{ĉ_A}` then `r_{ĉ_A}⁻¹` by (C2) for `ĉ_A`; so the left side is a composite of
unitors, equal to `l` then `r⁻¹` by the coherence of `H(E)`, followed by `1_{ĉ_A} ⊙ₘ G_U`. -/
theorem hatCell_naturality_id (A : D₀) :
    gcomp (α.hatCell c (unit A)) (hcompSq (idSq (c A).hat) (G.mapUnit A).inv) =
      gcomp (hcompSq (F.mapUnit A).inv (idSq (c A).hat))
        (gcomp (leftUnitor (c A).hat).hom (rightUnitor (c A).hat).inv) := by
  -- (T2) after the interchange law: `(1 ⊙ₘ (F_U ⊙ₘ 1))` then `MID_U = MID'` then `(1 ⊙ₘ (G_U ⊙ₘ 1))`
  have k1 := hcompSq_vcomp (idSq (unit (F.obj A))) (hcompSq (F.mapUnit A).hom (idSq (c A).hat))
    (c A).η (hcompSq (α.sq (unit A)) (c A).ε) (Category.id_comp (𝟙 (F.obj A)))
    (Category.id_comp (α.app A)) (Category.id_comp (𝟙 (G.obj A)))
  rw [id_vcomp, ← hcompSq_vcomp (F.mapUnit A).hom (idSq (c A).hat) (α.sq (unit A)) (c A).ε
    (Category.id_comp (α.app A)) (Category.id_comp (α.app A)) (Category.id_comp (𝟙 (G.obj A))),
    id_vcomp] at k1
  have k2 := hcompSq_vcomp (c A).η (hcompSq (unitSq (α.app A)) (c A).ε) (idSq (c A).hat)
    (hcompSq (G.mapUnit A).hom (idSq (unit (G.obj A)))) (Category.comp_id (𝟙 (F.obj A)))
    (Category.comp_id (α.app A)) (Category.comp_id (𝟙 (G.obj A)))
  rw [vcomp_id, ← hcompSq_vcomp (unitSq (α.app A)) (c A).ε (G.mapUnit A).hom
    (idSq (unit (G.obj A))) (Category.comp_id (α.app A)) (Category.comp_id (α.app A))
    (Category.comp_id (𝟙 (G.obj A))), vcomp_id] at k2
  have hn : DoubleCategoryStruct.vcomp (F.mapUnit A).hom (α.sq (unit A))
      (Category.id_comp (α.app A)) (Category.id_comp (α.app A)) =
      DoubleCategoryStruct.vcomp (unitSq (α.app A)) (G.mapUnit A).hom
        (Category.comp_id (α.app A)) (Category.comp_id (α.app A)) :=
    α.sq_unit' A _ _ _ _
  -- `MID' = η ⊙ₘ (U_{α_A} ⊙ₘ ε)` is structural: naturality of `l`, padding, (C2)
  have mid : hcompSq (c A).η (hcompSq (unitSq (α.app A)) (c A).ε) =
      DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.vcomp (hcompSq (idSq (unit (F.obj A))) (leftUnitor (c A).hat).hom)
          (gcomp (leftUnitor (c A).hat).hom (rightUnitor (c A).hat).inv)
          (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (𝟙 (G.obj A))))
        (hcompSq (idSq (c A).hat) (leftUnitor (unit (G.obj A))).inv)
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj A))) := by
    rw [hcompSq_unitSq_left_eq (c A).ε, hcompSq_vcomp_glob_left (c A).η (leftUnitor (c A).hat).hom
      (c A).ε (leftUnitor (unit (G.obj A))).inv, (c A).hcomp_eq]
  have key : DoubleCategoryStruct.vcomp
      (hcompSq (idSq (unit (F.obj A))) (hcompSq (F.mapUnit A).hom (idSq (c A).hat)))
      (hcompSq (c A).η (hcompSq (α.sq (unit A)) (c A).ε))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (𝟙 (G.obj A))) =
      DoubleCategoryStruct.vcomp (DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.vcomp (hcompSq (idSq (unit (F.obj A))) (leftUnitor (c A).hat).hom)
          (gcomp (leftUnitor (c A).hat).hom (rightUnitor (c A).hat).inv)
          (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (𝟙 (G.obj A))))
        (hcompSq (idSq (c A).hat) (leftUnitor (unit (G.obj A))).inv)
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj A))))
        (hcompSq (idSq (c A).hat) (hcompSq (G.mapUnit A).hom (idSq (unit (G.obj A)))))
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj A))) := by
    rw [← k1, hn, k2, mid]
  -- the bookkeeping in `H(E)`: `F_U` is invertible, `r` is natural, the rest is coherence
  have fin : ∀ (u : (⟨F.obj A⟩ : Horizontal E₀) ⟶ ⟨F.obj A⟩)
      (u' : (⟨G.obj A⟩ : Horizontal E₀) ⟶ ⟨G.obj A⟩) (h : (⟨F.obj A⟩ : Horizontal E₀) ⟶ ⟨G.obj A⟩)
      (φ : 𝟙 _ ⟶ u) (φ' : u ⟶ 𝟙 _) (ψ : 𝟙 _ ⟶ u') (ψ' : u' ⟶ 𝟙 _)
      (q : 𝟙 _ ≫ (u ≫ h) ⟶ h ≫ (u' ≫ 𝟙 _)),
      φ' ≫ φ = 𝟙 u → ψ ≫ ψ' = 𝟙 (𝟙 _) →
      𝟙 _ ◁ (φ ▷ h) ≫ q =
        (((𝟙 _ ◁ (λ_ h).hom) ≫ ((λ_ h).hom ≫ (ρ_ h).inv)) ≫ (h ◁ (λ_ (𝟙 _)).inv)) ≫
          h ◁ (ψ ▷ 𝟙 _) →
      (λ_ (u ≫ h)).inv ≫ q ≫ h ◁ (ρ_ u').hom ≫ h ◁ ψ' = φ' ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
    intro u u' h φ φ' ψ ψ' q hφ hψ hk
    have hq : q = 𝟙 _ ◁ (φ' ▷ h) ≫
        ((((𝟙 _ ◁ (λ_ h).hom) ≫ ((λ_ h).hom ≫ (ρ_ h).inv)) ≫ (h ◁ (λ_ (𝟙 _)).inv)) ≫
          h ◁ (ψ ▷ 𝟙 _)) := by
      rw [← hk, ← Category.assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, hφ,
        Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    have ht : h ◁ (ψ ▷ 𝟙 _) ≫ h ◁ (ρ_ u').hom ≫ h ◁ ψ' = h ◁ (ρ_ (𝟙 _)).hom := by
      rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
        Bicategory.rightUnitor_naturality_assoc, hψ, Category.comp_id]
    rw [hq]
    simp only [Category.assoc]
    rw [ht]
    bicategory
  unfold Transformation.hatCell
  simp only [gcomp_assoc]
  exact fin (F.mapHor (unit A)) (G.mapHor (unit A)) (c A).hat (F.mapUnit A).hom (F.mapUnit A).inv
    (G.mapUnit A).hom (G.mapUnit A).inv (hcompSq (c A).η (hcompSq (α.sq (unit A)) (c A).ε))
    (F.mapUnit A).inv_hom_id (G.mapUnit A).hom_inv_id key

/-- (i), the composition axiom (the second equation of Shulman's (eq:laxtransf-ax); the node's step
4), for an arbitrary transformation `α` and any family `c`: for `M : A ⇸ B`, `N : B ⇸ C`,
`α̂_{M ⊙ N}` then `(1_{ĉ_A} ⊙ₘ G_⊙⁻¹) = (F_⊙⁻¹ ⊙ₘ 1_{ĉ_C})` then `a` then `(1_{F M} ⊙ₘ α̂_N)` then `a⁻¹` then
`(α̂_M ⊙ₘ 1_{G N})` then `a` — Mathlib's `StrongTrans.naturality_comp` with `mapComp = F_⊙⁻¹`, `G_⊙⁻¹`
(`Horizontal.map_mapComp_hom`).

**Proof.** (T1) of `α` (`Transformation.sq_hcomp`) reads `F_⊙` then `α_{M ⊙ N} = (α_M ⊙ₘ α_N)` then `G_⊙`, so
`α_{M ⊙ N}` then `G_⊙⁻¹ = F_⊙⁻¹` then `(α_M ⊙ₘ α_N)`, and the left side equals
`(1_U ⊙ₘ F_⊙⁻¹ ⊙ₘ 1)` then `(η_{α_A} ⊙ₘ α_M ⊙ₘ α_N ⊙ₘ ε_{α_C})` up to unitors (interchange). Right side:
`(1_{F M} ⊙ₘ α̂_N)` then `(α̂_M ⊙ₘ 1_{G N})`, padded with unit squares into the rows
`row1 = 1_{U_{F A}} ⊙ₘ 1_{F M} ⊙ₘ η_{α_B} ⊙ₘ α_N ⊙ₘ ε_{α_C}` and `row2 = η_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B} ⊙ₘ 1_{G N} ⊙ₘ 1_{U_{G C}}`
(the boundaries match: `row1` ends at `U_{F A} ⊙ F M ⊙ ĉ_B ⊙ G N ⊙ U_{G C}`); by the interchange law
`row1` then `row2 = η_{α_A} ⊙ₘ α_M ⊙ₘ (η_{α_B}` then `ε_{α_B}) ⊙ₘ α_N ⊙ₘ ε_{α_C} = η_{α_A} ⊙ₘ α_M ⊙ₘ U_{α_B} ⊙ₘ α_N ⊙ₘ ε_{α_C}`
by (C1) for `ĉ_B` `= η_{α_A} ⊙ₘ α_M ⊙ₘ α_N ⊙ₘ ε_{α_C}` up to the unitor of `U_{G B}` (`leftUnitor_naturality`
at `α_N`); the associators and unitors on the two sides agree by the coherence of `H(E)`. -/
theorem hatCell_naturality_comp {A B C : D₀} (M : Hor A B) (N : Hor B C) :
    gcomp (α.hatCell c (M ⊙ N)) (hcompSq (idSq (c A).hat) (G.mapHcomp M N).inv) =
      gcomp (hcompSq (F.mapHcomp M N).inv (idSq (c C).hat))
        (gcomp (associator (F.mapHor M) (F.mapHor N) (c C).hat).hom
          (gcomp (hcompSq (idSq (F.mapHor M)) (α.hatCell c N))
            (gcomp (associator (F.mapHor M) (c B).hat (G.mapHor N)).inv
              (gcomp (hcompSq (α.hatCell c M) (idSq (G.mapHor N)))
                (associator (c A).hat (G.mapHor M) (G.mapHor N)).hom)))) := by
  -- (T1) after the interchange law: `(1 ⊙ₘ (F_⊙ ⊙ₘ 1))` then `Q = Q''` then `(1 ⊙ₘ (G_⊙ ⊙ₘ 1))`
  have k1 := hcompSq_vcomp (idSq (unit (F.obj A))) (hcompSq (F.mapHcomp M N).hom (idSq (c C).hat)) (c A).η
    (hcompSq (α.sq (M ⊙ N)) (c C).ε) (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A))
    (Category.id_comp (𝟙 (G.obj C)))
  rw [id_vcomp, ← hcompSq_vcomp (F.mapHcomp M N).hom (idSq (c C).hat) (α.sq (M ⊙ N)) (c C).ε
    (Category.id_comp (α.app A)) (Category.id_comp (α.app C)) (Category.id_comp (𝟙 (G.obj C))),
    id_vcomp] at k1
  have k2 := hcompSq_vcomp (c A).η (hcompSq (hcompSq (α.sq M) (α.sq N)) (c C).ε) (idSq (c A).hat)
    (hcompSq (G.mapHcomp M N).hom (idSq (unit (G.obj C)))) (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (α.app A))
    (Category.comp_id (𝟙 (G.obj C)))
  rw [vcomp_id, ← hcompSq_vcomp (hcompSq (α.sq M) (α.sq N)) (c C).ε (G.mapHcomp M N).hom (idSq (unit (G.obj C)))
    (Category.comp_id (α.app A)) (Category.comp_id (α.app C)) (Category.comp_id (𝟙 (G.obj C))),
    vcomp_id] at k2
  have hn : DoubleCategoryStruct.vcomp (F.mapHcomp M N).hom (α.sq (M ⊙ N)) (Category.id_comp (α.app A))
      (Category.id_comp (α.app C)) =
      DoubleCategoryStruct.vcomp (hcompSq (α.sq M) (α.sq N)) (G.mapHcomp M N).hom (Category.comp_id (α.app A))
        (Category.comp_id (α.app C)) :=
    α.sq_hcomp' M N _ _ _ _
  have key : DoubleCategoryStruct.vcomp (hcompSq (idSq (unit (F.obj A))) (hcompSq (F.mapHcomp M N).hom (idSq (c C).hat))) (hcompSq (c A).η (hcompSq (α.sq (M ⊙ N)) (c C).ε))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (𝟙 (G.obj C))) =
      DoubleCategoryStruct.vcomp (hcompSq (c A).η (hcompSq (hcompSq (α.sq M) (α.sq N)) (c C).ε)) (hcompSq (idSq (c A).hat) (hcompSq (G.mapHcomp M N).hom (idSq (unit (G.obj C)))))
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj C))) := by
    rw [← k1, hn, k2]
  -- `Q'' = (1 ⊙ₘ a)` then `Flat` then `(1 ⊙ₘ a⁻¹)` (naturality of `a`, padding)
  have hQF : (hcompSq (c A).η (hcompSq (hcompSq (α.sq M) (α.sq N)) (c C).ε)) = gcomp (hcompSq (idSq (unit (F.obj A))) (associator (F.mapHor M) (F.mapHor N) (c C).hat).hom)
      (gcomp (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (α.sq N) (c C).ε))) (hcompSq (idSq (c A).hat) (associator (G.mapHor M) (G.mapHor N) (unit (G.obj C))).inv)) := by
    rw [hcompSq_hcompSq_eq (α.sq M) (α.sq N) (c C).ε,
      hcompSq_vcomp_glob_left (c A).η (associator (F.mapHor M) (F.mapHor N) (c C).hat).hom (hcompSq (α.sq M) (hcompSq (α.sq N) (c C).ε)) (associator (G.mapHor M) (G.mapHor N) (unit (G.obj C))).inv,
      vcomp_comp_id_eq_gcomp, vcomp_id_comp_eq_gcomp', gcomp_assoc]
  -- `Q5 = (1 ⊙ₘ (1 ⊙ₘ l))` then `Flat` then `(1 ⊙ₘ (1 ⊙ₘ l⁻¹))` (naturality of `l` at `α_N ⊙ₘ ε_C`, padding)
  have gm := hcompSq_vcomp (DoubleCategoryStruct.vcomp (idSq (F.mapHor M)) (α.sq M) (Category.id_comp (α.app A))
      (Category.id_comp (α.app B)))
    (DoubleCategoryStruct.vcomp (leftUnitor ((F.mapHor N) ⊙ (c C).hat)).hom (hcompSq (α.sq N) (c C).ε) (Category.id_comp (α.app B)) (Category.id_comp (𝟙 (G.obj C))))
    (idSq (G.mapHor M)) (leftUnitor ((G.mapHor N) ⊙ (unit (G.obj C)))).inv (Category.comp_id (α.app A)) (Category.comp_id (α.app B))
    (Category.comp_id (𝟙 (G.obj C)))
  rw [hcompSq_vcomp (idSq (F.mapHor M)) (leftUnitor ((F.mapHor N) ⊙ (c C).hat)).hom (α.sq M) (hcompSq (α.sq N) (c C).ε) (Category.id_comp (α.app A))
    (Category.id_comp (α.app B)) (Category.id_comp (𝟙 (G.obj C))), vcomp_id, id_vcomp] at gm
  have hQ5F : (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (unitSq (α.app B)) (hcompSq (α.sq N) (c C).ε)))) = gcomp (hcompSq (idSq (unit (F.obj A))) (hcompSq (idSq (F.mapHor M)) (leftUnitor ((F.mapHor N) ⊙ (c C).hat)).hom))
      (gcomp (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (α.sq N) (c C).ε))) (hcompSq (idSq (c A).hat) (hcompSq (idSq (G.mapHor M)) (leftUnitor ((G.mapHor N) ⊙ (unit (G.obj C)))).inv))) := by
    rw [hcompSq_unitSq_left_eq (hcompSq (α.sq N) (c C).ε), gm,
      hcompSq_vcomp_glob_left (c A).η (hcompSq (idSq (F.mapHor M)) (leftUnitor ((F.mapHor N) ⊙ (c C).hat)).hom) (hcompSq (α.sq M) (hcompSq (α.sq N) (c C).ε))
        (hcompSq (idSq (G.mapHor M)) (leftUnitor ((G.mapHor N) ⊙ (unit (G.obj C)))).inv),
      vcomp_comp_id_eq_gcomp, vcomp_id_comp_eq_gcomp', gcomp_assoc]
  -- `Row1` then `Row2 = Q5` (the interchange law in five columns, (C1) for `ĉ_B`)
  have hR12 : gcomp (hcompSq (idSq (unit (F.obj A))) (hcompSq (idSq (F.mapHor M)) (hcompSq (c B).η (hcompSq (α.sq N) (c C).ε)))) (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C))))))) = (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (unitSq (α.app B)) (hcompSq (α.sq N) (c C).ε)))) := by
    have h := hcompSq_vcomp (idSq (unit (F.obj A))) (hcompSq (idSq (F.mapHor M)) (hcompSq (c B).η (hcompSq (α.sq N) (c C).ε))) (c A).η
      (hcompSq (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))))) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A)) (Category.id_comp (𝟙 (G.obj C)))
    rw [id_vcomp, ← hcompSq_vcomp (idSq (F.mapHor M)) (hcompSq (c B).η (hcompSq (α.sq N) (c C).ε)) (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))))
        (Category.id_comp (α.app A)) (Category.id_comp (α.app B)) (Category.id_comp (𝟙 (G.obj C))),
      id_vcomp, ← hcompSq_vcomp (c B).η (hcompSq (α.sq N) (c C).ε) (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))) (Category.id_comp (α.app B))
        (Category.comp_id (α.app B)) (Category.id_comp (𝟙 (G.obj C))),
      (c B).vcomp_eq, ← hcompSq_vcomp (α.sq N) (c C).ε (idSq (G.mapHor N)) (idSq (unit (G.obj C)))
        (Category.comp_id (α.app B)) (Category.comp_id (α.app C)) (Category.id_comp (𝟙 (G.obj C))),
      vcomp_id, vcomp_id] at h
    exact h.symm
  -- `(Q_M ⊙ₘ 1) ⊙ₘ 1 = a` then `a` then `(1 ⊙ₘ a)` then `Row2` then `(1 ⊙ₘ a⁻¹)` then `a⁻¹` then `a⁻¹`
  have hR2 : hcompSq (hcompSq (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)) (idSq (G.mapHor N))) (idSq (unit (G.obj C))) =
      gcomp (associator ((unit (F.obj A)) ⊙ ((F.mapHor M) ⊙ (c B).hat)) (G.mapHor N) (unit (G.obj C))).hom (gcomp (associator (unit (F.obj A)) ((F.mapHor M) ⊙ (c B).hat) ((G.mapHor N) ⊙ (unit (G.obj C)))).hom (gcomp (hcompSq (idSq (unit (F.obj A))) (associator (F.mapHor M) (c B).hat ((G.mapHor N) ⊙ (unit (G.obj C)))).hom)
        (gcomp (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C))))))) (gcomp (hcompSq (idSq (c A).hat) (associator (G.mapHor M) (unit (G.obj B)) ((G.mapHor N) ⊙ (unit (G.obj C)))).inv) (gcomp (associator (c A).hat ((G.mapHor M) ⊙ (unit (G.obj B))) ((G.mapHor N) ⊙ (unit (G.obj C)))).inv (associator ((c A).hat ⊙ ((G.mapHor M) ⊙ (unit (G.obj B)))) (G.mapHor N) (unit (G.obj C))).inv))))) := by
    rw [hcompSq_hcompSq_eq (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)) (idSq (G.mapHor N)) (idSq (unit (G.obj C))),
      hcompSq_hcompSq_eq (c A).η (hcompSq (α.sq M) (c B).ε) (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))),
      hcompSq_hcompSq_eq (α.sq M) (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))),
      hcompSq_vcomp_glob_left (c A).η (associator (F.mapHor M) (c B).hat ((G.mapHor N) ⊙ (unit (G.obj C)))).hom (hcompSq (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C)))))) (associator (G.mapHor M) (unit (G.obj B)) ((G.mapHor N) ⊙ (unit (G.obj C)))).inv,
      vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp,
      vcomp_id_comp_eq_gcomp', vcomp_id_comp_eq_gcomp', vcomp_id_comp_eq_gcomp']
    simp only [gcomp_assoc]
  -- the bookkeeping in `H(E)`: `F_⊙` invertible, `r` natural, the rows in place, coherence
  have fin : ∀ (m : (⟨F.obj A⟩ : Horizontal E₀) ⟶ (⟨F.obj B⟩ : Horizontal E₀)) (n : (⟨F.obj B⟩ : Horizontal E₀) ⟶ (⟨F.obj C⟩ : Horizontal E₀)) (mn : (⟨F.obj A⟩ : Horizontal E₀) ⟶ (⟨F.obj C⟩ : Horizontal E₀)) (m' : (⟨G.obj A⟩ : Horizontal E₀) ⟶ (⟨G.obj B⟩ : Horizontal E₀))
      (n' : (⟨G.obj B⟩ : Horizontal E₀) ⟶ (⟨G.obj C⟩ : Horizontal E₀)) (mn' : (⟨G.obj A⟩ : Horizontal E₀) ⟶ (⟨G.obj C⟩ : Horizontal E₀)) (ha : (⟨F.obj A⟩ : Horizontal E₀) ⟶ (⟨G.obj A⟩ : Horizontal E₀)) (hb : (⟨F.obj B⟩ : Horizontal E₀) ⟶ (⟨G.obj B⟩ : Horizontal E₀)) (hc : (⟨F.obj C⟩ : Horizontal E₀) ⟶ (⟨G.obj C⟩ : Horizontal E₀))
      (φ : m ≫ n ⟶ mn) (φ' : mn ⟶ m ≫ n) (ψ : m' ≫ n' ⟶ mn') (ψ' : mn' ⟶ m' ≫ n')
      (q : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (mn ≫ hc) ⟶ ha ≫ (mn' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)))
      (q2 : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ ((m ≫ n) ≫ hc) ⟶ ha ≫ ((m' ≫ n') ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)))
      (fl : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ (n ≫ hc)) ⟶ ha ≫ (m' ≫ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))))
      (q5 : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ (𝟙 (⟨F.obj B⟩ : Horizontal E₀) ≫ (n ≫ hc))) ⟶ ha ≫ (m' ≫ (𝟙 (⟨G.obj B⟩ : Horizontal E₀) ≫ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)))))
      (qN : 𝟙 (⟨F.obj B⟩ : Horizontal E₀) ≫ (n ≫ hc) ⟶ hb ≫ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))) (qM : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ hb) ⟶ ha ≫ (m' ≫ 𝟙 (⟨G.obj B⟩ : Horizontal E₀)))
      (r2 : 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ (hb ≫ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)))) ⟶ ha ≫ (m' ≫ (𝟙 (⟨G.obj B⟩ : Horizontal E₀) ≫ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))))),
      φ' ≫ φ = 𝟙 mn → ψ ≫ ψ' = 𝟙 (m' ≫ n') →
      𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (φ ▷ hc) ≫ q = q2 ≫ ha ◁ (ψ ▷ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)) →
      q2 = 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (α_ m n hc).hom ≫ fl ≫ ha ◁ (α_ m' n' (𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv →
      q5 = 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (m ◁ (λ_ (n ≫ hc)).hom) ≫ fl ≫ ha ◁ (m' ◁ (λ_ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv) →
      𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (m ◁ qN) ≫ r2 = q5 →
      (qM ▷ n') ▷ 𝟙 (⟨G.obj C⟩ : Horizontal E₀) = (α_ (𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ hb)) n' (𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫ (α_ (𝟙 (⟨F.obj A⟩ : Horizontal E₀)) (m ≫ hb) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫
        𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (α_ m hb (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫ r2 ≫ ha ◁ (α_ m' (𝟙 (⟨G.obj B⟩ : Horizontal E₀)) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv ≫ (α_ ha (m' ≫ 𝟙 (⟨G.obj B⟩ : Horizontal E₀)) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv ≫
        (α_ (ha ≫ (m' ≫ 𝟙 (⟨G.obj B⟩ : Horizontal E₀))) n' (𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv →
      (λ_ (mn ≫ hc)).inv ≫ q ≫ ha ◁ (ρ_ mn').hom ≫ ha ◁ ψ' =
        φ' ▷ hc ≫ (α_ m n hc).hom ≫ m ◁ ((λ_ (n ≫ hc)).inv ≫ qN ≫ hb ◁ (ρ_ n').hom) ≫
          (α_ m hb n').inv ≫ ((λ_ (m ≫ hb)).inv ≫ qM ≫ ha ◁ (ρ_ m').hom) ▷ n' ≫ (α_ ha m' n').hom := by
    intro m n mn m' n' mn' ha hb hc φ φ' ψ ψ' q q2 fl q5 qN qM r2 hφ hψ hk hQF hQ5F hR12 hR2
    have hq : q = 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (φ' ▷ hc) ≫ q2 ≫ ha ◁ (ψ ▷ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)) := by
      rw [← hk, ← Category.assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, hφ,
        Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    have ht : ha ◁ (ψ ▷ 𝟙 (⟨G.obj C⟩ : Horizontal E₀)) ≫ ha ◁ (ρ_ mn').hom ≫ ha ◁ ψ' = ha ◁ (ρ_ (m' ≫ n')).hom := by
      rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
        Bicategory.rightUnitor_naturality_assoc, hψ, Category.comp_id]
    have coh1 : φ' ▷ hc ≫ (α_ m n hc).hom ≫ m ◁ ((λ_ (n ≫ hc)).inv ≫ qN ≫ hb ◁ (ρ_ n').hom) ≫
          (α_ m hb n').inv ≫ ((λ_ (m ≫ hb)).inv ≫ qM ≫ ha ◁ (ρ_ m').hom) ▷ n' ≫ (α_ ha m' n').hom =
        φ' ▷ hc ≫ (α_ m n hc).hom ≫ (λ_ (m ≫ (n ≫ hc))).inv ≫ 𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (m ◁ (λ_ (n ≫ hc)).inv) ≫
          𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (m ◁ qN) ≫
          𝟙 (⟨F.obj A⟩ : Horizontal E₀) ◁ (α_ m hb (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv ≫ (α_ (𝟙 (⟨F.obj A⟩ : Horizontal E₀)) (m ≫ hb) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv ≫
          (α_ (𝟙 (⟨F.obj A⟩ : Horizontal E₀) ≫ (m ≫ hb)) n' (𝟙 (⟨G.obj C⟩ : Horizontal E₀))).inv ≫
          (qM ▷ n') ▷ 𝟙 (⟨G.obj C⟩ : Horizontal E₀) ≫
          (α_ (ha ≫ (m' ≫ 𝟙 (⟨G.obj B⟩ : Horizontal E₀))) n' (𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫ (α_ ha (m' ≫ 𝟙 (⟨G.obj B⟩ : Horizontal E₀)) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫
          ha ◁ (α_ m' (𝟙 (⟨G.obj B⟩ : Horizontal E₀)) (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom ≫
          ha ◁ (m' ◁ (λ_ (n' ≫ 𝟙 (⟨G.obj C⟩ : Horizontal E₀))).hom) ≫ ha ◁ (m' ◁ (ρ_ n').hom) := by
      bicategory
    rw [hq, coh1, hR2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom_assoc]
    rw [ht, reassoc_of% hR12, hQ5F, hQF]
    bicategory
  unfold Transformation.hatCell
  simp only [gcomp_assoc]
  exact fin (F.mapHor M) (F.mapHor N) (F.mapHor (M ⊙ N)) (G.mapHor M) (G.mapHor N) (G.mapHor (M ⊙ N)) (c A).hat (c B).hat (c C).hat (F.mapHcomp M N).hom (F.mapHcomp M N).inv (G.mapHcomp M N).hom (G.mapHcomp M N).inv (hcompSq (c A).η (hcompSq (α.sq (M ⊙ N)) (c C).ε)) (hcompSq (c A).η (hcompSq (hcompSq (α.sq M) (α.sq N)) (c C).ε)) (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (α.sq N) (c C).ε))) (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (unitSq (α.app B)) (hcompSq (α.sq N) (c C).ε))))
    (hcompSq (c B).η (hcompSq (α.sq N) (c C).ε)) (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)) (hcompSq (c A).η (hcompSq (α.sq M) (hcompSq (c B).ε (hcompSq (idSq (G.mapHor N)) (idSq (unit (G.obj C))))))) (F.mapHcomp M N).inv_hom_id (G.mapHcomp M N).hom_inv_id key hQF hQ5F hR12 hR2

end OplaxAxioms

/-! ### (i) The inverse of the hat cell, and the hat of an invertible transformation -/

section Hat

variable (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A))

/-- The inverse `ψ_M` of the hat cell of an invertible transformation `e` (Shulman's composite,
lines 1466-1474, with `α̂_B` read for the misprint `α̌_A`; the node's step 15):
`(1_{ĉ_A} ⊙ₘ r⁻¹)` then `((ε_{α_A}` then `U_{α_A⁻¹}) ⊙ₘ α_M⁻¹ ⊙ₘ (U_{α_B⁻¹}` then `η_{α_B}))` then `l`, a globular
square `ĉ_A ⊙ G M → F M ⊙ ĉ_B`. The two inner squares are those of Lemma 3.20 exhibiting `ĉ_A`, `ĉ_B` as
conjoints of `α_A⁻¹`, `α_B⁻¹`: `ε_{α_A}` then `U_{α_A⁻¹} : ĉ_A → U_{G A} → U_{F A}` lies over
`(α_A ≫ α_A⁻¹, 𝟙 ≫ α_A⁻¹) = (𝟙, α_A⁻¹)` and `U_{α_B⁻¹}` then `η_{α_B} : U_{G B} → U_{F B} → ĉ_B` over
`(α_B⁻¹ ≫ 𝟙, α_B⁻¹ ≫ α_B) = (α_B⁻¹, 𝟙)`, with `α_M⁻¹ = e.inv.sq M` over `(α_A⁻¹, α_B⁻¹)` between them. -/
def hatCellInv {A B : D₀} (M : Hor A B) :
    Sq (𝟙 (F.obj A)) (𝟙 (G.obj B)) ((c A).hat ⊙ G.mapHor M) (F.mapHor M ⊙ (c B).hat) :=
  gcomp (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).inv)
    (gcomp
      (hcompSq
        (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A)
          (Category.id_comp (e.inv.app A)))
        (hcompSq (e.inv.sq M)
          (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B))
            (app_inv_hom_id e B))))
      (leftUnitor (F.mapHor M ⊙ (c B).hat)).hom)

/-- `α̂_M` then `ψ_M = 1` (the node's step 15). **Proof.** By the interchange law the middle rows give
`(η_{α_A}` then `ε_{α_A}` then `U_{α_A⁻¹}) ⊙ₘ (α_M` then `α_M⁻¹) ⊙ₘ (ε_{α_B}` then `U_{α_B⁻¹}` then `η_{α_B})
= (U_{α_A}` then `U_{α_A⁻¹}) ⊙ₘ 1_{F M} ⊙ₘ Y_B = 1_{U_{F A}} ⊙ₘ 1_{F M} ⊙ₘ Y_B` ((C1) for `ĉ_A`,
`sq_hom_inv_id`, `U` a functor), with `Y_B := ε_{α_B}` then `U_{α_B⁻¹}` then `η_{α_B} : ĉ_B → ĉ_B` globular;
`Y_B = 1` because `η_{α_B}` then `Y_B` then `ε_{α_B} = U_{α_B}` then `U_{α_B⁻¹}` then `U_{α_B} = U_{α_B}` ((C1)
twice), so `Y_B` satisfies (3.9) for the pair `(ĉ_B, ĉ_B)` and equals `θ_{ĉ_B, ĉ_B} = 1` by the uniqueness
of Lemma 3.8 (`Companion.thetaHom_unique`) and Lemma 3.10 (`Companion.thetaHom_self`) — the
computation of step 4 of Lemma 3.20. The remaining unitors cancel by the coherence of `H(E)`. -/
theorem hatCell_hatCellInv {A B : D₀} (M : Hor A B) :
    gcomp (e.hom.hatCell c M) (hatCellInv e c M) = idSq (F.mapHor M ⊙ (c B).hat) := by
  -- the middle rows: `η_A` then `ε_A` then `U_{α_A⁻¹} = 1_U` ((C1), `U` a functor)
  have hA : DoubleCategoryStruct.vcomp (c A).η (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A)))
      (Category.id_comp (𝟙 (F.obj A))) (app_hom_inv_id e A) = idSq (unit (F.obj A)) := by
    rw [← vcomp_assoc (c A).η (c A).ε (unitSq (e.inv.app A)) (Category.id_comp (e.hom.app A))
      (Category.comp_id (e.hom.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))
      (app_hom_inv_id e A) (app_hom_inv_id e A) (Category.id_comp (𝟙 (F.obj A)))
      (app_hom_inv_id e A), (c A).vcomp_eq, ← unitSq_comp (app_hom_inv_id e A), unitSq_id]
  -- `Y_B = ε_B` then `U_{α_B⁻¹}` then `η_B = 1` (Lemma 3.20, `Companion.conjointOfIso_aux_eq_id`)
  have hB : DoubleCategoryStruct.vcomp (c B).ε (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B))
      (app_hom_inv_id e B) (Category.id_comp (𝟙 (G.obj B))) = idSq (c B).hat := by
    rw [← vcomp_assoc (c B).ε (unitSq (e.inv.app B)) (c B).η (app_hom_inv_id e B)
      (Category.id_comp (e.inv.app B)) (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)
      (Category.id_comp (𝟙 (F.obj B))) (app_inv_hom_id e B) (app_hom_inv_id e B)
      (Category.id_comp (𝟙 (G.obj B)))]
    exact Companion.conjointOfIso_aux_eq_id (appIso e B) (c B)
  -- the interchange law: `MID` then `MIDinv = (η_A then X) ⊙ₘ ((α_M then α_M⁻¹) ⊙ₘ (ε_B then Y)) = 1`
  have hmid : gcomp (hcompSq (c A).η (hcompSq (e.hom.sq M) (c B).ε)) (hcompSq (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (hcompSq (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)))) = idSq (unit (F.obj A) ⊙ (F.mapHor M ⊙ (c B).hat)) := by
    have h := hcompSq_vcomp (c A).η (hcompSq (e.hom.sq M) (c B).ε) (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (hcompSq (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)))
      (Category.id_comp (𝟙 (F.obj A))) (app_hom_inv_id e A) (Category.id_comp (𝟙 (G.obj B)))
    rw [← hcompSq_vcomp (e.hom.sq M) (c B).ε (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)) (app_hom_inv_id e A)
      (app_hom_inv_id e B) (Category.id_comp (𝟙 (G.obj B))), hA, sq_hom_inv_id e M, hB,
      hcompSq_id, hcompSq_id] at h
    exact h.symm
  -- the unitors cancel
  unfold Transformation.hatCell hatCellInv
  simp only [gcomp_assoc]
  rw [← gcomp_assoc (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).hom)
      (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).inv),
    ← hcompSq_idSq_gcomp, (rightUnitor (G.mapHor M)).hom_inv_id, hcompSq_id, id_gcomp,
    ← gcomp_assoc (hcompSq (c A).η (hcompSq (e.hom.sq M) (c B).ε)), hmid, id_gcomp, (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv_hom_id]

/-- `ψ_M` then `α̂_M = 1` (the node's step 15, the other composite): by the interchange law it is
`Y_A ⊙ₘ 1_{G M} ⊙ₘ (U_{α_B⁻¹}` then `U_{α_B})` up to unitors, with `Y_A := ε_{α_A}` then `U_{α_A⁻¹}` then
`η_{α_A} = 1` as in `hatCell_hatCellInv` and `U_{α_B⁻¹}` then `U_{α_B} = U_{𝟙} = 1`. -/
theorem hatCellInv_hatCell {A B : D₀} (M : Hor A B) :
    gcomp (hatCellInv e c M) (e.hom.hatCell c M) = idSq ((c A).hat ⊙ G.mapHor M) := by
  -- `Y_A = ε_A` then `U_{α_A⁻¹}` then `η_A = 1` (Lemma 3.20, `Companion.conjointOfIso_aux_eq_id`)
  have hA : DoubleCategoryStruct.vcomp (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (c A).η
      (Category.id_comp (𝟙 (F.obj A))) (app_inv_hom_id e A) = idSq (c A).hat :=
    Companion.conjointOfIso_aux_eq_id (appIso e A) (c A)
  -- `U_{α_B⁻¹}` then `η_B` then `ε_B = U_{α_B⁻¹}` then `U_{α_B} = 1_U` ((C1), `U` a functor)
  have hB : DoubleCategoryStruct.vcomp (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)) (c B).ε
      (app_inv_hom_id e B) (Category.id_comp (𝟙 (G.obj B))) = idSq (unit (G.obj B)) := by
    rw [vcomp_assoc (unitSq (e.inv.app B)) (c B).η (c B).ε (Category.comp_id (e.inv.app B))
      (app_inv_hom_id e B) (Category.id_comp (e.hom.app B)) (Category.comp_id (e.hom.app B))
      (app_inv_hom_id e B) (Category.id_comp (𝟙 (G.obj B))) (app_inv_hom_id e B)
      (app_inv_hom_id e B), (c B).vcomp_eq, ← unitSq_comp (app_inv_hom_id e B), unitSq_id]
  -- the interchange law: `MIDinv` then `MID = (X then η_A) ⊙ₘ ((α_M⁻¹ then α_M) ⊙ₘ (Y then ε_B)) = 1`
  have hmid : gcomp (hcompSq (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (hcompSq (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)))) (hcompSq (c A).η (hcompSq (e.hom.sq M) (c B).ε)) = idSq ((c A).hat ⊙ (G.mapHor M ⊙ unit (G.obj B))) := by
    have h := hcompSq_vcomp (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (hcompSq (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B))) (c A).η (hcompSq (e.hom.sq M) (c B).ε)
      (Category.id_comp (𝟙 (F.obj A))) (app_inv_hom_id e A) (Category.id_comp (𝟙 (G.obj B)))
    rw [← hcompSq_vcomp (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)) (e.hom.sq M) (c B).ε (app_inv_hom_id e A)
      (app_inv_hom_id e B) (Category.id_comp (𝟙 (G.obj B))), hA, sq_inv_hom_id e M, hB,
      hcompSq_id, hcompSq_id] at h
    exact h.symm
  -- the unitors cancel
  unfold Transformation.hatCell hatCellInv
  simp only [gcomp_assoc]
  rw [← gcomp_assoc (leftUnitor (F.mapHor M ⊙ (c B).hat)).hom
      (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv,
    (leftUnitor (F.mapHor M ⊙ (c B).hat)).hom_inv_id, id_gcomp, ← gcomp_assoc (hcompSq (DoubleCategoryStruct.vcomp (c A).ε (unitSq (e.inv.app A)) (app_hom_inv_id e A) (Category.id_comp (e.inv.app A))) (hcompSq (e.inv.sq M) (DoubleCategoryStruct.vcomp (unitSq (e.inv.app B)) (c B).η (Category.comp_id (e.inv.app B)) (app_inv_hom_id e B)))), hmid,
    id_gcomp, ← hcompSq_idSq_gcomp, (rightUnitor (G.mapHor M)).inv_hom_id, hcompSq_id]

/-- **Shulman, Theorem 4.6 (i), for any family of companion structures.** The hat
`hatOf e c : H(F) ⇒ H(G)` of an invertible transformation `e : F ≅ G` built from a family `c` of
companion structures on its components: a pseudonatural transformation (Mathlib
`Pseudofunctor.StrongTrans`) with components `ĉ_A` and naturality isomorphisms the hat cells
`α̂_M = hatCell e.hom c M` (Shulman's (eq:oplax-2cell)) with inverses `ψ_M = hatCellInv e c M`
(`hatCell_hatCellInv`, `hatCellInv_hatCell`); the three axioms are `hatCell_naturality_naturality`,
`hatCell_naturality_id`, `hatCell_naturality_comp` at `e.hom`, which hold for any transformation. The
hat of Theorem 4.6 is `hat e := hatOf e (chosen companions)`; the check is `hatOf e.symm (c20 e)`. -/
def hatOf : Horizontal.map F ⟶ Horizontal.map G where
  app a := (c a.as).hat
  naturality M :=
    { hom := e.hom.hatCell c M
      inv := hatCellInv e c M
      hom_inv_id := hatCell_hatCellInv e c M
      inv_hom_id := hatCellInv_hatCell e c M }
  naturality_naturality x := hatCell_naturality_naturality e.hom c x
  naturality_id a := hatCell_naturality_id e.hom c a.as
  naturality_comp M N := hatCell_naturality_comp e.hom c M N

@[simp] theorem hatOf_app (a : Horizontal D₀) : (hatOf e c).app a = (c a.as).hat := rfl
theorem hatOf_naturality_hom {a b : Horizontal D₀} (M : a ⟶ b) :
    ((hatOf e c).naturality M).hom = e.hom.hatCell c M := rfl
theorem hatOf_naturality_inv {a b : Horizontal D₀} (M : a ⟶ b) :
    ((hatOf e c).naturality M).inv = hatCellInv e c M := rfl

end Hat

section Fibrant

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- **Shulman, Theorem 4.6 (i).** The hat `α̂ : H(F) ⇒ H(G)` of an invertible transformation
`e : F ≅ G` (`α = e.hom`): the pseudonatural transformation with components the chosen companions
`α̂_A` of the `α_A` (`Fibrant.companion`) and naturality isomorphisms the hat cells
`α̂_M : F M ⊙ α̂_B ≅ α̂_A ⊙ G M` (`hatOf` with the chosen structures). -/
def hat (e : F ≅ G) : Horizontal.map F ⟶ Horizontal.map G :=
  hatOf e (fun A => Fibrant.companion (e.hom.app A))

@[simp] theorem hat_app (e : F ≅ G) (a : Horizontal D₀) :
    (hat e).app a = (Fibrant.companion (e.hom.app a.as)).hat := rfl
theorem hat_naturality_hom (e : F ≅ G) {a b : Horizontal D₀} (M : a ⟶ b) :
    ((hat e).naturality M).hom = e.hom.hatCell (fun A => Fibrant.companion (e.hom.app A)) M := rfl

/-- (ii) The companion structure `c20_A` of `α_A⁻¹` carried by the chosen conjoint `α̌_A` of `α_A`
(the dual of Lemma 3.20, `Conjoint.companionOfIso`; the node's step 5 (b)): squares
`η^{c20}_A = U_{α_A⁻¹}` then `η'_{α_A} : U_{G A} → α̌_A` over `(𝟙, α_A⁻¹)` and `ε^{c20}_A = ε'_{α_A}` then
`U_{α_A⁻¹} : α̌_A → U_{F A}` over `(α_A⁻¹, 𝟙)`; its 1-cell is `α̌_A` (`Conjoint.companionOfIso`'s `hat` is
the conjoint's `check`). -/
def c20 (e : F ≅ G) (A : D₀) : Companion (e.inv.app A) :=
  Conjoint.companionOfIso (appIso e A) (Fibrant.conjoint (e.hom.app A))

@[simp] theorem c20_hat (e : F ≅ G) (A : D₀) :
    (c20 e A).hat = (Fibrant.conjoint (e.hom.app A)).check := rfl

/-- **Shulman, Theorem 4.6 (ii).** The check `α̌ : H(G) ⇒ H(F)` of an invertible transformation
`e : F ≅ G`: the hat of `α⁻¹ = e.inv` (`e.symm`) in the structures `c20` on the chosen conjoints
(the node's step 5 (c)): components the chosen conjoints `α̌_A`, naturality isomorphisms
`α̌^M = l⁻¹` then `(η^{c20}_A ⊙ₘ α_M⁻¹ ⊙ₘ ε^{c20}_B)` then `r : G M ⊙ α̌_B ≅ α̌_A ⊙ F M`, whose inverses are
Shulman's lax 2-cells `α̌_M = r⁻¹` then `(ε'_{α_A} ⊙ₘ α_M ⊙ₘ η'_{α_B})` then `l` ('The construction of `α̌`
is dual, using conjoints'; the identification is the node's step 15). -/
def check (e : F ≅ G) : Horizontal.map G ⟶ Horizontal.map F :=
  hatOf e.symm (c20 e)

@[simp] theorem check_app (e : F ≅ G) (a : Horizontal D₀) :
    (check e).app a = (Fibrant.conjoint (e.hom.app a.as)).check := rfl

/-! ### (iii) The pseudonatural adjoint equivalence -/

/-- The component `u_A : U_{F A} ≅ α̂_A ⊙ α̌_A` of the unit of the adjoint equivalence `α̂ ⊣ α̌`
(the node's (iii)): the unit of the adjoint equivalence `α̂_A ⊣ α̌_A` of Lemma 3.21
(`Companion.adjEquiv` at the isomorphism `α_A`), whose `hom` is `θ_{U_{F A}, α̂_A ⊙ α̌_A}`, equal to
Shulman's `(unitor)` then `(η_{α_A} ⊙ₘ η'_{α_A})` (`Companion.adjUnit_eq_theta`). -/
def hatUnitApp (e : F ≅ G) (A : D₀) :
    (Pseudofunctor.StrongTrans.id (Horizontal.map F)).app ⟨A⟩ ≅
      (Pseudofunctor.StrongTrans.vcomp (hat e) (check e)).app ⟨A⟩ :=
  (Companion.adjEquiv (appIso e A) (Fibrant.companion (e.hom.app A))
    (Fibrant.conjoint (e.hom.app A))).unit

/-- The component `c_A : α̌_A ⊙ α̂_A ≅ U_{G A}` of the counit of `α̂ ⊣ α̌` (the node's (iii)): the counit
of `Companion.adjEquiv` at `α_A`, whose `hom` is `θ_{α̌_A ⊙ α̂_A, U_{G A}}`, equal to Shulman's
`(ε'_{α_A} ⊙ₘ ε_{α_A})` then `(unitor)` (`Companion.adjCounit_eq_theta`). -/
def hatCounitApp (e : F ≅ G) (A : D₀) :
    (Pseudofunctor.StrongTrans.vcomp (check e) (hat e)).app ⟨A⟩ ≅
      (Pseudofunctor.StrongTrans.id (Horizontal.map G)).app ⟨A⟩ :=
  (Companion.adjEquiv (appIso e A) (Fibrant.companion (e.hom.app A))
    (Fibrant.conjoint (e.hom.app A))).counit

/-- (iii) The modification axiom of the unit `u : 1_{H(F)} ⇛ α̂ ⊙ α̌` (Mathlib
`Pseudofunctor.StrongTrans.isoMk`'s naturality; the node's step 16): for `M : A ⇸ B`,
`(F M ◁ u_B)` then `(α̂ ⊙ α̌)_M = (1_{H(F)})_M` then `(u_A ▷ F M)`, where `(α̂ ⊙ α̌)_M = a⁻¹` then `(α̂_M ▷ α̌_B)` then
`a` then `(α̂_A ◁ α̌^M)` then `a⁻¹` (`StrongTrans.vcomp`) and `(1_{H(F)})_M = r` then `l⁻¹`.

**Proof** (the node's steps 6 and 16). After composing with `α̂_A ◁ α̌_M` (`α̌_M = (α̌^M)⁻¹`, step 15)
this is Shulman's first conjunctional equation (CT1), lines 1385-1398:
`(F M ◁ u_B)` then `(α̂_M ▷ α̌_B) = (u_A ▷ F M)` then `(α̂_A ◁ α̌_M)` as 2-cells `F M ⇒ α̂_A ⊙ G M ⊙ α̌_B`. Left
side: `row1 = 1_{U_{F A}} ⊙ₘ 1_{F M} ⊙ₘ η_{α_B} ⊙ₘ η'_{α_B}` then `row2 = η_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B} ⊙ₘ 1_{α̌_B}`,
which by the interchange law is `η_{α_A} ⊙ₘ α_M ⊙ₘ (η_{α_B}` then `ε_{α_B}) ⊙ₘ η'_{α_B} = η_{α_A} ⊙ₘ α_M ⊙ₘ U_{α_B} ⊙ₘ
η'_{α_B}` ((C1) for `α̂_B`) `= η_{α_A} ⊙ₘ α_M ⊙ₘ η'_{α_B}` up to the unitor of `U_{F B}` — Shulman's middle
pasting. Right side: `row1' = η_{α_A} ⊙ₘ η'_{α_A} ⊙ₘ 1_{F M} ⊙ₘ 1_{U_{F B}}` then `row2' = 1_{α̂_A} ⊙ₘ ε'_{α_A} ⊙ₘ α_M
⊙ₘ η'_{α_B}`, which is `η_{α_A} ⊙ₘ (η'_{α_A}` then `ε'_{α_A}) ⊙ₘ α_M ⊙ₘ η'_{α_B} = η_{α_A} ⊙ₘ U_{α_A} ⊙ₘ α_M ⊙ₘ η'_{α_B}`
((C1') for `α̌_A`) `= η_{α_A} ⊙ₘ α_M ⊙ₘ η'_{α_B}` up to the unitor of `U_{F A}`. Both sides are this square
conjugated by unitors and associators between the same 1-cells, hence equal (coherence of `H(E)`).
The unit `u_A` enters through `Companion.adjUnit_eq_theta`. -/
theorem hatUnit_naturality (e : F ≅ G) {a b : Horizontal D₀} (M : a ⟶ b) :
    (Horizontal.map F).map M ◁ (hatUnitApp e b.as).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp (hat e) (check e)).naturality M).hom =
      ((Pseudofunctor.StrongTrans.id (Horizontal.map F)).naturality M).hom ≫
        (hatUnitApp e a.as).hom ▷ (Horizontal.map F).map M := by
  have h2 : ((Pseudofunctor.StrongTrans.id (Horizontal.map F)).naturality M).hom =
      Transformation.hatCell (𝟙 F) (fun A => Companion.unit (F.obj A)) M :=
    Transformation.hatCell_id_unit F M
  have hc : ∀ (α : Transformation F F) (h : α = 𝟙 F) (c : ∀ A, Companion (α.app A)),
      Transformation.hatCell (𝟙 F)
        (fun A => (c A).cast (congrArg (fun t : Transformation F F => t.app A) h)) M =
      Transformation.hatCell α c M :=
    fun α h c => Transformation.hatCell_cast α (𝟙 F) h c M
  have h1 : ((Pseudofunctor.StrongTrans.vcomp (hat e) (check e)).naturality M).hom =
      Transformation.hatCell (e.hom ≫ e.inv)
        (fun A => (Fibrant.companion (e.hom.app A)).comp (c20 e A)) M :=
    Transformation.hatCell_vcomp' e.hom e.inv (fun A => Fibrant.companion (e.hom.app A)) (c20 e) M
  rw [h1, h2, ← hc (e.hom ≫ e.inv) e.hom_inv_id
    (fun A => (Fibrant.companion (e.hom.app A)).comp (c20 e A))]
  exact Transformation.hat_theta_modification_eq' (𝟙 F) (fun A => Companion.unit (F.obj A))
    (fun A => Companion.cast (congrArg (fun t : Transformation F F => t.app A) e.hom_inv_id)
      ((Fibrant.companion (e.hom.app A)).comp (c20 e A))) M

/-- (iii) The modification axiom of the counit `c : α̌ ⊙ α̂ ⇛ 1_{H(G)}` (the node's steps 7 and 16):
`(G M ◁ c_B)` then `(1_{H(G)})_M = (α̌ ⊙ α̂)_M` then `(c_A ▷ G M)`.

**Proof.** After composing with `α̌_M ▷ α̂_B` this is Shulman's second conjunctional equation (CT2),
'the second is dual', written out: `(α̌_M ▷ α̂_B)` then `(G M ◁ c_B) = (α̌_A ◁ α̂_M)` then `(c_A ▷ G M)` as
2-cells `α̌_A ⊙ F M ⊙ α̂_B ⇒ G M`. Left side: `row1 = ε'_{α_A} ⊙ₘ α_M ⊙ₘ η'_{α_B} ⊙ₘ 1_{α̂_B}` then
`row2 = 1_{U_{G A}} ⊙ₘ 1_{G M} ⊙ₘ ε'_{α_B} ⊙ₘ ε_{α_B}`; interchange: `ε'_{α_A} ⊙ₘ α_M ⊙ₘ (η'_{α_B}` then `ε'_{α_B}) ⊙ₘ
ε_{α_B} = ε'_{α_A} ⊙ₘ α_M ⊙ₘ U_{α_B} ⊙ₘ ε_{α_B}` ((C1') for `α̌_B`) `= ε'_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B}` up to a unitor.
Right side: `row1' = 1_{α̌_A} ⊙ₘ η_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B}` then `row2' = ε'_{α_A} ⊙ₘ ε_{α_A} ⊙ₘ 1_{G M} ⊙ₘ 1_{U_{G B}}`;
interchange: `ε'_{α_A} ⊙ₘ (η_{α_A}` then `ε_{α_A}) ⊙ₘ α_M ⊙ₘ ε_{α_B} = ε'_{α_A} ⊙ₘ U_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B}` ((C1) for
`α̂_A`) `= ε'_{α_A} ⊙ₘ α_M ⊙ₘ ε_{α_B}` up to a unitor. Equal by coherence. The counit `c_A` enters through
`Companion.adjCounit_eq_theta`. -/
theorem hatCounit_naturality (e : F ≅ G) {a b : Horizontal D₀} (M : a ⟶ b) :
    (Horizontal.map G).map M ◁ (hatCounitApp e b.as).hom ≫
        ((Pseudofunctor.StrongTrans.id (Horizontal.map G)).naturality M).hom =
      ((Pseudofunctor.StrongTrans.vcomp (check e) (hat e)).naturality M).hom ≫
        (hatCounitApp e a.as).hom ▷ (Horizontal.map G).map M := by
  have h2 : ((Pseudofunctor.StrongTrans.id (Horizontal.map G)).naturality M).hom =
      Transformation.hatCell (𝟙 G) (fun A => Companion.unit (G.obj A)) M :=
    Transformation.hatCell_id_unit G M
  have hc : ∀ (α : Transformation G G) (h : α = 𝟙 G) (c : ∀ A, Companion (α.app A)),
      Transformation.hatCell (𝟙 G)
        (fun A => (c A).cast (congrArg (fun t : Transformation G G => t.app A) h)) M =
      Transformation.hatCell α c M :=
    fun α h c => Transformation.hatCell_cast α (𝟙 G) h c M
  have h1 : ((Pseudofunctor.StrongTrans.vcomp (check e) (hat e)).naturality M).hom =
      Transformation.hatCell (e.inv ≫ e.hom)
        (fun A => (c20 e A).comp (Fibrant.companion (e.hom.app A))) M :=
    Transformation.hatCell_vcomp' e.inv e.hom (c20 e) (fun A => Fibrant.companion (e.hom.app A)) M
  rw [h1, h2, ← hc (e.inv ≫ e.hom) e.inv_hom_id
    (fun A => (c20 e A).comp (Fibrant.companion (e.hom.app A)))]
  exact Transformation.hat_theta_modification_eq' (𝟙 G)
    (fun A => Companion.cast (congrArg (fun t : Transformation G G => t.app A) e.inv_hom_id)
      ((c20 e A).comp (Fibrant.companion (e.hom.app A))))
    (fun A => Companion.unit (G.obj A)) M

/-- (iii) The unit `u : 1_{H(F)} ≅ α̂ ⊙ α̌`, an invertible modification (an isomorphism of the
hom-category of the bicategory of pseudofunctors, `Pseudofunctor.StrongTrans.isoMk`) with components
`u_A` (`hatUnitApp`) and the modification axiom `hatUnit_naturality`. -/
def hatUnit (e : F ≅ G) : 𝟙 (Horizontal.map F) ≅ hat e ≫ check e :=
  Pseudofunctor.StrongTrans.isoMk (fun a => hatUnitApp e a.as) (fun M => hatUnit_naturality e M)

/-- (iii) The counit `c : α̌ ⊙ α̂ ≅ 1_{H(G)}`, an invertible modification with components `c_A`
(`hatCounitApp`) and the modification axiom `hatCounit_naturality`. -/
def hatCounit (e : F ≅ G) : check e ≫ hat e ≅ 𝟙 (Horizontal.map G) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => hatCounitApp e a.as) (fun M => hatCounit_naturality e M)

/-- (iii) The triangle identity of `α̂ ⊣ α̌` in the bicategory of pseudofunctors (the node's step 16):
the whiskerings, associators and unitors of `Bicat_ps(H(D), H(E))` are those of `H(E)` componentwise,
so this is the left triangle identity of `α̂_A ⊣ α̌_A` at every `A`, `Companion.adjEquiv`'s
`left_triangle` (Lemma 3.21, `Companion.adj_left_triangle`), read through `Pseudofunctor.StrongTrans.homCategory.ext`. -/
theorem hatAdjEquiv_left_triangle (e : F ≅ G) :
    Bicategory.leftZigzagIso (hatUnit e) (hatCounit e) =
      Bicategory.leftUnitor (hat e) ≪≫ (Bicategory.rightUnitor (hat e)).symm := by
  apply Iso.ext
  rw [Bicategory.leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  have h := congrArg Iso.hom (Companion.adjEquiv (appIso e a.as)
    (Fibrant.companion (e.hom.app a.as)) (Fibrant.conjoint (e.hom.app a.as))).left_triangle
  rw [Bicategory.leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom] at h
  exact h

/-- **Shulman, Theorem 4.6 (iii).** The pseudonatural adjoint equivalence `(α̂, α̌, u, c)`
(`Cattrace.Pseudofunctor.AdjEquiv`, Mathlib's `Bicategory.Equivalence` in the bicategory of
pseudofunctors `H(D) → H(E)`) of an invertible transformation `e : F ≅ G`: hom `α̂ = hat e`, inv
`α̌ = check e`, unit `u = hatUnit e`, counit `c = hatCounit e`, triangle `hatAdjEquiv_left_triangle`.
Its component at `A` is the adjoint equivalence `α̂_A ⊣ α̌_A` of Lemma 3.21 (`Companion.adjEquiv`). -/
def hatAdjEquiv (e : F ≅ G) : Cattrace.Pseudofunctor.AdjEquiv (Horizontal.map F) (Horizontal.map G) where
  hom := hat e
  inv := check e
  unit := hatUnit e
  counit := hatCounit e
  left_triangle := hatAdjEquiv_left_triangle e

@[simp] theorem hatAdjEquiv_hom (e : F ≅ G) : (hatAdjEquiv e).hom = hat e := rfl
@[simp] theorem hatAdjEquiv_inv (e : F ≅ G) : (hatAdjEquiv e).inv = check e := rfl

/-! ### (iv) Functoriality: the composition and unit constraints -/

/-- The component `m^{α,β}_A : (β ∘ α)^_A ≅ α̂_A ⊙ β̂_A` of the composition constraint (the node's
step 8): the canonical isomorphism `θ` of Lemma 3.8 (`Companion.theta`) between the chosen companion
of `β_A ∘ α_A = (e ≪≫ e').hom.app A` and the composite companion structure of Lemma 3.13
(`Companion.comp`) on `α̂_A ⊙ β̂_A`. -/
def hatCompApp (e : F ≅ G) (e' : G ≅ K) (A : D₀) :
    (hat (e ≪≫ e')).app ⟨A⟩ ≅ (Pseudofunctor.StrongTrans.vcomp (hat e) (hat e')).app ⟨A⟩ :=
  (Companion.theta (Fibrant.companion ((e ≪≫ e').hom.app A))
    ((Fibrant.companion (e.hom.app A)).comp (Fibrant.companion (e'.hom.app A)))).toIso

/-- (iv)(a) `m^{α,β}` is a modification (the node's step 10; the step Shulman does not state):
`(F M ◁ m_B)` then `(α̂ ⊙ β̂)_M = (β ∘ α)^_M` then `(m_A ▷ K M)`.

**Proof.** By `lem_hat_comp_structures` (`Transformation.hatCell_vcomp'`, module
`Cattrace.DoubleCategory.HatComp`) the naturality 2-cell of `α̂ ⊙ β̂ = StrongTrans.vcomp` at `M` is the
hat cell of `β ∘ α = e.hom ≫ e'.hom` in the composite structures, `hatCell (fun A => comp_A) M`, and
`(β ∘ α)^_M` is its hat cell in the chosen structures; the axiom is then
`lem_hat_change_of_companions` (`Transformation.hat_theta_modification_eq'`, module
`Cattrace.DoubleCategory.HatChangeOfCompanions`) for the transformation `β ∘ α` with the two families
`chosen` and `comp`, i.e. the identities (θa) `η` then `θ = η'` and (θb) `θ` then `ε' = ε` of
`Companion.η_vcomp_thetaHom_eq` / `thetaHom_vcomp_ε_eq` at `A` and `B` (Shulman's 'two applications of
(3.2)', line 1529), after the interchange law and the naturality of `l`, `r`. -/
theorem hatComp_naturality (e : F ≅ G) (e' : G ≅ K) {a b : Horizontal D₀} (M : a ⟶ b) :
    (Horizontal.map F).map M ◁ (hatCompApp e e' b.as).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp (hat e) (hat e')).naturality M).hom =
      ((hat (e ≪≫ e')).naturality M).hom ≫ (hatCompApp e e' a.as).hom ▷ (Horizontal.map K).map M := by
  have h1 : ((Pseudofunctor.StrongTrans.vcomp (hat e) (hat e')).naturality M).hom =
      Transformation.hatCell (e.hom ≫ e'.hom)
        (fun A => (Fibrant.companion (e.hom.app A)).comp (Fibrant.companion (e'.hom.app A))) M :=
    Transformation.hatCell_vcomp' e.hom e'.hom (fun A => Fibrant.companion (e.hom.app A))
      (fun A => Fibrant.companion (e'.hom.app A)) M
  rw [h1]
  exact Transformation.hat_theta_modification_eq' (e ≪≫ e').hom
    (fun A => Fibrant.companion ((e ≪≫ e').hom.app A))
    (fun A => (Fibrant.companion (e.hom.app A)).comp (Fibrant.companion (e'.hom.app A))) M

/-- **Shulman, Theorem 4.6 (iv), the composition constraint.** The invertible modification
`m^{α,β} : (β ∘ α)^ ≅ α̂ ⊙ β̂` (`Pseudofunctor.StrongTrans.isoMk`) with components the `θ`'s
`hatCompApp` and the modification axiom `hatComp_naturality`. -/
def hatComp (e : F ≅ G) (e' : G ≅ K) : hat (e ≪≫ e') ≅ hat e ≫ hat e' :=
  Pseudofunctor.StrongTrans.isoMk (fun a => hatCompApp e e' a.as) (fun M => hatComp_naturality e e' M)

/-- The component `i^F_A : (1_F)^_A ≅ U_{F A}` of the unit constraint (the node's step 8): the `θ` of
Lemma 3.8 between the chosen companion of `1_{F A} = (Iso.refl F).hom.app A` and the companion
structure of Lemma 3.12 on `U_{F A}` (`Companion.unit`). -/
def hatIdApp (F : DoubleFunctor D₀ E₀) (A : D₀) :
    (hat (Iso.refl F)).app ⟨A⟩ ≅ (Pseudofunctor.StrongTrans.id (Horizontal.map F)).app ⟨A⟩ :=
  (Companion.theta (Fibrant.companion ((Iso.refl F).hom.app A)) (Companion.unit (F.obj A))).toIso

/-- (iv)(a) `i^F` is a modification (the node's step 11): `(F M ◁ i_B)` then `(1_{H(F)})_M = (1_F)^_M`
then `(i_A ▷ F M)`.

**Proof.** The identity pseudonatural transformation `1_{H(F)}` (`StrongTrans.id`) has naturality
2-cells `r` then `l⁻¹ : F M ⊙ U_{F B} ⇒ U_{F A} ⊙ F M`, which is the hat cell of `1_F` built from the
structures of Lemma 3.12 (`ε = η = 1_U`): `l⁻¹` then `(1_{U_{F A}} ⊙ₘ 1_{F M} ⊙ₘ 1_{U_{F B}})` then `r = l⁻¹` then
`r = r` then `l⁻¹` by the coherence of `H(E)`. The modification axiom is then the computation of
`hatComp_naturality` for the transformation `1_F` with the chosen structures and those of Lemma
3.12 (`lem_hat_change_of_companions`, `Transformation.hat_theta_modification_eq'`), using (θa), (θb). -/
theorem hatId_naturality (F : DoubleFunctor D₀ E₀) {a b : Horizontal D₀} (M : a ⟶ b) :
    (Horizontal.map F).map M ◁ (hatIdApp F b.as).hom ≫
        ((Pseudofunctor.StrongTrans.id (Horizontal.map F)).naturality M).hom =
      ((hat (Iso.refl F)).naturality M).hom ≫ (hatIdApp F a.as).hom ▷ (Horizontal.map F).map M := by
  have h2 : ((Pseudofunctor.StrongTrans.id (Horizontal.map F)).naturality M).hom =
      Transformation.hatCell (𝟙 F) (fun A => Companion.unit (F.obj A)) M :=
    Transformation.hatCell_id_unit F M
  rw [h2]
  exact Transformation.hat_theta_modification_eq' (𝟙 F)
    (fun A => Fibrant.companion ((Iso.refl F).hom.app A)) (fun A => Companion.unit (F.obj A)) M

/-- **Shulman, Theorem 4.6 (iv), the unit constraint.** The invertible modification
`i^F : (1_F)^ ≅ 1_{H(F)}` with components the `θ`'s `hatIdApp` and the modification axiom
`hatId_naturality`. -/
def hatId (F : DoubleFunctor D₀ E₀) : hat (Iso.refl F) ≅ 𝟙 (Horizontal.map F) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => hatIdApp F a.as) (fun M => hatId_naturality F M)

/-- (iv)(b) Associativity of the composition constraint (the node's steps 12-13; Shulman lines
1414-1424), in the shape of Mathlib's `pseudofunctorOfIsLocallyDiscrete`: for `α : F ≅ G`,
`β : G ≅ K`, `γ : K ≅ L`,
`m^{β∘α,γ}` then `(m^{α,β} ▷ γ̂)` then `a_{α̂,β̂,γ̂} = eqToHom` then `m^{α,γ∘β}` then `(α̂ ◁ m^{β,γ})`, where
`eqToHom : hat ((α ≪≫ β) ≪≫ γ) ⟶ hat (α ≪≫ (β ≪≫ γ))` is the cast along `Iso.trans_assoc` — the
`map₂` of the associator of the locally discrete source.

LEAN SHAPE: the chosen companions of `(α_A ≫ β_A) ≫ γ_A` and of `α_A ≫ (β_A ≫ γ_A)` are different terms,
so the two hats are not syntactically equal and the cast is needed; the node's "the same chosen
companion" (step 13) holds modulo it.

**Proof** (componentwise at `A`, through `homCategory.ext`). Both sides are `θ`'s between companion
structures of `γ_A β_A α_A`. Left: `m^{β∘α,γ}_A = θ_{(γβα)^, (βα)^ ⊙ γ̂}`; `m^{α,β}_A ▷ γ̂_A = θ_{(βα)^, α̂ ⊙ β̂} ⊙ₘ
θ_{γ̂,γ̂} = θ_{(βα)^ ⊙ γ̂, (α̂ ⊙ β̂) ⊙ γ̂}` (Lemmas 3.10, 3.14, `shulman_symmetric_3_10`, `3_14`, composite
structures); `a_{α̂,β̂,γ̂} = θ_{(α̂ ⊙ β̂) ⊙ γ̂, α̂ ⊙ (β̂ ⊙ γ̂)}` (`lem_theta_assoc`); so the left side is
`θ_{(γβα)^, α̂ ⊙ (β̂ ⊙ γ̂)}` by Lemma 3.11 twice (`Companion.thetaHom_trans`). Right: `m^{α,γ∘β}_A = θ_{(γβα)^,
α̂ ⊙ (γβ)^}`; `α̂_A ◁ m^{β,γ}_A = θ_{α̂,α̂} ⊙ₘ θ_{(γβ)^, β̂ ⊙ γ̂} = θ_{α̂ ⊙ (γβ)^, α̂ ⊙ (β̂ ⊙ γ̂)}` (3.10, 3.14); the
composite is `θ_{(γβα)^, α̂ ⊙ (β̂ ⊙ γ̂)}` (3.11), the cast carrying the chosen companion of the other
bracketing (`Companion.cast`, `theta_cast_eq` of `Cattrace.DoubleCategory.ThetaFunctorConstraints`). -/
theorem hatComp_assoc (e : F ≅ G) (e' : G ≅ K) (e'' : K ≅ L) :
    (hatComp (e ≪≫ e') e'').hom ≫ (hatComp e e').hom ▷ hat e'' ≫
        (α_ (hat e) (hat e') (hat e'')).hom =
      eqToHom (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')) ≫
        (hatComp e (e' ≪≫ e'')).hom ≫ hat e ◁ (hatComp e' e'').hom := by
  have eA : ∀ {η θ : Horizontal.map F ⟶ Horizontal.map L} (h : η = θ) (a : Horizontal D₀),
      (eqToHom h).as.app a =
        eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map L => t.app a) h) := by
    intro η θ h a
    subst h
    rfl
  have eθ : ∀ {X Y : E₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal E₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) :=
    fun f g p => Companion.eqToHom_hat_app f g p
  have hcast : ∀ {X Y : E₀} {f g : X ⟶ Y} (p : f = g) (c c' : Companion f),
      Companion.thetaHom (c.cast p) (c'.cast p) = Companion.thetaHom c c' :=
    fun p c c' => Companion.thetaHom_cast_cast p c c'
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- the left side: `θ ; (θ ▷ ĉ'') ; a` is one `θ` (Lemmas 3.14, 3.11; the associator is a `θ` by
  -- `Companion.thetaHom_assoc`, `lem_theta_assoc_associator`)
  have s1 : (hcompSq (Companion.thetaHom (Fibrant.companion ((e ≪≫ e').hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as)))) (idSq (Fibrant.companion (e''.hom.app a.as)).hat)) = (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) := Companion.theta_hcomp_idSq _ _ _
  have s2 : (associator (Fibrant.companion (e.hom.app a.as)).hat (Fibrant.companion (e'.hom.app a.as)).hat (Fibrant.companion (e''.hom.app a.as)).hat).hom = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) := (Companion.thetaHom_assoc (Fibrant.companion (e.hom.app a.as)) (Fibrant.companion (e'.hom.app a.as)) (Fibrant.companion (e''.hom.app a.as))).symm
  have s3 : gcomp (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))) (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) = (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) := Companion.thetaHom_trans _ _ _
  have s4 : (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as))))) := (hcast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))).symm
  have s5 : gcomp (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as))))) (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) := Companion.thetaHom_trans _ _ _
  have hLHS : gcomp (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))) (gcomp (hcompSq (Companion.thetaHom (Fibrant.companion ((e ≪≫ e').hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as)))) (idSq (Fibrant.companion (e''.hom.app a.as)).hat)) (associator (Fibrant.companion (e.hom.app a.as)).hat (Fibrant.companion (e'.hom.app a.as)).hat (Fibrant.companion (e''.hom.app a.as)).hat).hom) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) :=
    (congrArg (fun z => gcomp (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))) z) (congrArg₂ (fun x y => gcomp x y) s1 s2)).trans
      ((gcomp_assoc (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))) (Companion.thetaHom (f := (((e ≪≫ e') ≪≫ e'').hom.app a.as)) ((Fibrant.companion ((e ≪≫ e').hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))))).symm.trans
        ((congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))))) s3).trans ((congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))).comp (Fibrant.companion (e''.hom.app a.as)))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))))) s4).trans s5)))
  -- the right side: `eqToHom ; θ ; (ĉ ◁ θ)` is the same `θ` (`eθ`, Lemmas 3.14, 3.11)
  have r1 : (hcompSq (idSq (Fibrant.companion (e.hom.app a.as)).hat) (Companion.thetaHom (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)) ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) = (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) := Companion.idSq_hcomp_theta _ _ _
  have r2 : gcomp (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)))) (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) = (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) := Companion.thetaHom_trans _ _ _
  have e3 : (eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map L => t.app a) (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')))) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as))) := eθ (((e ≪≫ e') ≪≫ e'').hom.app a.as) ((e ≪≫ (e' ≪≫ e'')).hom.app a.as) (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as))
  have r3 : gcomp (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as))) (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) := Companion.thetaHom_trans _ _ _
  have hRHS : gcomp (eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map L => t.app a) (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')))) (gcomp (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)))) (hcompSq (idSq (Fibrant.companion (e.hom.app a.as)).hat) (Companion.thetaHom (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)) ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))))) = (Companion.thetaHom (Companion.cast (Category.assoc (e.hom.app a.as) (e'.hom.app a.as) (e''.hom.app a.as)) (Fibrant.companion (((e ≪≫ e') ≪≫ e'').hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))) :=
    (congrArg (fun z => gcomp (eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map L => t.app a) (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')))) z) (congrArg (fun y => gcomp (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)))) y) r1)).trans
      ((congrArg (fun z => gcomp (eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map L => t.app a) (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')))) z) r2).trans ((congrArg (fun z => gcomp z (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as)))))) e3).trans r3))
  have eA' := eA (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')) a
  exact hLHS.trans (hRHS.symm.trans (congrArg (fun z => gcomp z (gcomp (Companion.thetaHom (f := ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) (Fibrant.companion ((e ≪≫ (e' ≪≫ e'')).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)))) (hcompSq (idSq (Fibrant.companion (e.hom.app a.as)).hat) (Companion.thetaHom (Fibrant.companion ((e' ≪≫ e'').hom.app a.as)) ((Fibrant.companion (e'.hom.app a.as)).comp (Fibrant.companion (e''.hom.app a.as))))))) eA').symm)

/-- (iv)(b) The left unit axiom (the node's step 14; Shulman line 1425, 'The same argument applies to
the axioms for the unit constraint'), in the shape of `pseudofunctorOfIsLocallyDiscrete`'s
`map₂_left_unitor`: `m^{1_F,α}` then `(i^F ▷ α̂)` then `l_{α̂} = eqToHom`, the cast along `Iso.refl_trans`
(`hat (Iso.refl F ≪≫ e) ⟶ hat e`; LEAN SHAPE: the chosen companions of `𝟙 ≫ α_A` and `α_A` differ).

**Proof** (componentwise). `θ_{α̂, (1_F)^ ⊙ α̂}` then `(θ_{(1_F)^, U_{F A}} ⊙ₘ θ_{α̂,α̂})` then `l_{α̂} = θ_{α̂, (1_F)^ ⊙ α̂}`
then `θ_{(1_F)^ ⊙ α̂, U_{F A} ⊙ α̂}` then `θ_{U_{F A} ⊙ α̂, α̂}` (Lemmas 3.10, 3.14; Lemma 3.15,
`shulman_symmetric_3_15`, gives `l_{α̂}⁻¹ = θ_{α̂, U ⊙ α̂}`, so `l_{α̂} = θ_{U ⊙ α̂, α̂}` by the inverse clause of
3.11) `= θ_{α̂_A, α̂_A} = 1_{α̂_A}` (3.11, 3.10), modulo the cast. -/
theorem hatComp_id_left (e : F ≅ G) :
    (hatComp (Iso.refl F) e).hom ≫ (hatId F).hom ▷ hat e ≫ (λ_ (hat e)).hom =
      eqToHom (congrArg (hat (F := F) (G := G)) (Iso.refl_trans e)) := by
  have eA : ∀ {η θ : Horizontal.map F ⟶ Horizontal.map G} (h : η = θ) (a : Horizontal D₀),
      (eqToHom h).as.app a =
        eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map G => t.app a) h) := by
    intro η θ h a
    subst h
    rfl
  have eθ : ∀ {X Y : E₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal E₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) :=
    fun f g p => Companion.eqToHom_hat_app f g p
  have hcast : ∀ {X Y : E₀} {f g : X ⟶ Y} (p : f = g) (c c' : Companion f),
      Companion.thetaHom (c.cast p) (c'.cast p) = Companion.thetaHom c c' :=
    fun p c c' => Companion.thetaHom_cast_cast p c c'
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  rw [eA]
  -- the three components are `θ`'s (Lemmas 3.14, 3.15, 3.11, 3.10), chained by Lemma 3.11
  have s1 : (hcompSq (Companion.thetaHom (Fibrant.companion ((Iso.refl F).hom.app a.as)) (Companion.unit (F.obj a.as))) (idSq (Fibrant.companion (e.hom.app a.as)).hat)) = (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) := Companion.theta_hcomp_idSq _ _ _
  have s2 : (leftUnitor (Fibrant.companion (e.hom.app a.as)).hat).hom = (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) :=
    (congrArg GlobularIso.inv (GlobularIso.ext (e := Companion.theta (Fibrant.companion (e.hom.app a.as)) (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))))
      (e' := (leftUnitor (Fibrant.companion (e.hom.app a.as)).hat).symm) (Companion.theta_unit_left (Fibrant.companion (e.hom.app a.as))))).symm
  have s3 : gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) = (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) := Companion.thetaHom_trans _ _ _
  have s4 : (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) = (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as))) (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as))))) := (hcast (Category.id_comp (e.hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))).symm
  have s5 : gcomp (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as))) (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as))))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) = (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as))) (Fibrant.companion (e.hom.app a.as))) := Companion.thetaHom_trans _ _ _
  have t1 : gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (gcomp (hcompSq (Companion.thetaHom (Fibrant.companion ((Iso.refl F).hom.app a.as)) (Companion.unit (F.obj a.as))) (idSq (Fibrant.companion (e.hom.app a.as)).hat)) (leftUnitor (Fibrant.companion (e.hom.app a.as)).hat).hom) = gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as)))) :=
    congrArg (fun z => gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) z) (congrArg₂ (fun x y => gcomp x y) s1 s2)
  have t2 : gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as)))) = gcomp (gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as))))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) :=
    (gcomp_assoc (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as)))).symm
  have t3 : gcomp (gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) ((Fibrant.companion ((Iso.refl F).hom.app a.as)).comp (Fibrant.companion (e.hom.app a.as))) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as))))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) = gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) := congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as)))) s3
  have t4 : gcomp (Companion.thetaHom (f := ((Iso.refl F ≪≫ e).hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) = gcomp (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) (Fibrant.companion ((Iso.refl F ≪≫ e).hom.app a.as))) (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as))))) (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as))) := congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.id_comp (e.hom.app a.as)) ((Companion.unit (F.obj a.as)).comp (Fibrant.companion (e.hom.app a.as)))) (Fibrant.companion (e.hom.app a.as)))) s4
  have t6 := (eθ ((Iso.refl F ≪≫ e).hom.app a.as) (e.hom.app a.as) (Category.id_comp (e.hom.app a.as))).symm
  exact t1.trans (t2.trans (t3.trans (t4.trans (s5.trans t6))))

/-- (iv)(b) The right unit axiom (the node's step 14), in the shape of
`pseudofunctorOfIsLocallyDiscrete`'s `map₂_right_unitor`: `m^{α,1_G}` then `(α̂ ◁ i^G)` then `r_{α̂} = eqToHom`,
the cast along `Iso.trans_refl` (`hat (e ≪≫ Iso.refl G) ⟶ hat e`).

**Proof** (componentwise). `θ_{α̂, α̂ ⊙ (1_G)^}` then `(θ_{α̂,α̂} ⊙ₘ θ_{(1_G)^, U_{G A}})` then `r_{α̂} = θ_{α̂, α̂ ⊙ (1_G)^}`
then `θ_{α̂ ⊙ (1_G)^, α̂ ⊙ U}` then `θ_{α̂ ⊙ U, α̂} = 1` likewise (Lemmas 3.10, 3.11, 3.14, 3.15), modulo the cast. -/
theorem hatComp_id_right (e : F ≅ G) :
    (hatComp e (Iso.refl G)).hom ≫ hat e ◁ (hatId G).hom ≫ (ρ_ (hat e)).hom =
      eqToHom (congrArg (hat (F := F) (G := G)) (Iso.trans_refl e)) := by
  have eA : ∀ {η θ : Horizontal.map F ⟶ Horizontal.map G} (h : η = θ) (a : Horizontal D₀),
      (eqToHom h).as.app a =
        eqToHom (congrArg (fun t : Horizontal.map F ⟶ Horizontal.map G => t.app a) h) := by
    intro η θ h a
    subst h
    rfl
  have eθ : ∀ {X Y : E₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal E₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) :=
    fun f g p => Companion.eqToHom_hat_app f g p
  have hcast : ∀ {X Y : E₀} {f g : X ⟶ Y} (p : f = g) (c c' : Companion f),
      Companion.thetaHom (c.cast p) (c'.cast p) = Companion.thetaHom c c' :=
    fun p c c' => Companion.thetaHom_cast_cast p c c'
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  rw [eA]
  -- the three components are `θ`'s (Lemmas 3.14, 3.15, 3.11, 3.10), chained by Lemma 3.11
  have s1 : (hcompSq (idSq (Fibrant.companion (e.hom.app a.as)).hat) (Companion.thetaHom (Fibrant.companion ((Iso.refl G).hom.app a.as)) (Companion.unit (G.obj a.as)))) = (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) := Companion.idSq_hcomp_theta _ _ _
  have s2 : (rightUnitor (Fibrant.companion (e.hom.app a.as)).hat).hom = (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) :=
    (congrArg GlobularIso.inv (GlobularIso.ext (e := Companion.theta (Fibrant.companion (e.hom.app a.as)) (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))))
      (e' := (rightUnitor (Fibrant.companion (e.hom.app a.as)).hat).symm) (Companion.theta_unit_right (Fibrant.companion (e.hom.app a.as))))).symm
  have s3 : gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) = (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) := Companion.thetaHom_trans _ _ _
  have s4 : (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) = (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as))) (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as))))) := (hcast (Category.comp_id (e.hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))).symm
  have s5 : gcomp (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as))) (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as))))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) = (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as))) (Fibrant.companion (e.hom.app a.as))) := Companion.thetaHom_trans _ _ _
  have t1 : gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (gcomp (hcompSq (idSq (Fibrant.companion (e.hom.app a.as)).hat) (Companion.thetaHom (Fibrant.companion ((Iso.refl G).hom.app a.as)) (Companion.unit (G.obj a.as)))) (rightUnitor (Fibrant.companion (e.hom.app a.as)).hat).hom) = gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as)))) :=
    congrArg (fun z => gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) z) (congrArg₂ (fun x y => gcomp x y) s1 s2)
  have t2 : gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as)))) = gcomp (gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as))))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) :=
    (gcomp_assoc (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as)))).symm
  have t3 : gcomp (gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as)))) (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion ((Iso.refl G).hom.app a.as))) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as))))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) = gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) := congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as)))) s3
  have t4 : gcomp (Companion.thetaHom (f := ((e ≪≫ Iso.refl G).hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) = gcomp (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) (Fibrant.companion ((e ≪≫ Iso.refl G).hom.app a.as))) (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as))))) (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as))) := congrArg (fun z => gcomp z (Companion.thetaHom (Companion.cast (Category.comp_id (e.hom.app a.as)) ((Fibrant.companion (e.hom.app a.as)).comp (Companion.unit (G.obj a.as)))) (Fibrant.companion (e.hom.app a.as)))) s4
  have t6 := (eθ ((e ≪≫ Iso.refl G).hom.app a.as) (e.hom.app a.as) (Category.comp_id (e.hom.app a.as))).symm
  exact t1.trans (t2.trans (t3.trans (t4.trans (s5.trans t6))))

end Fibrant

end Transformation

end Cattrace.DoubleCategory
