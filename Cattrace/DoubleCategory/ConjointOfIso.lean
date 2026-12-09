import Mathlib.CategoryTheory.Iso
import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Theta

/-!
# A companion of a vertical isomorphism is a conjoint of its inverse

DAG node `shulman_symmetric_3_20`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.20
(`thm:comp-iso`, statement lines 1109-1112, proof lines 1114-1130): if `f : A → B` is a vertical
isomorphism with a companion `f̂`, then `f̂` is a conjoint of `f⁻¹`, with the conjoint squares
`ε` then `U_{f⁻¹}` and `U_{f⁻¹}` then `η`; dually (Shulman line 702, "all have dual versions for
conjoints") a conjoint of an isomorphism is a companion of its inverse. The weak symmetric monoidal
bicategory `H(D)` of Shulman's Theorem 5.1 (`shulman_symmetric_5_1`) takes the adjoint inverses `a^•`,
`L^•`, `R^•`, `b^•` of its constraint equivalences to be the conjoints `ǎ`, `Ľ`, `Ř`, `š`; this lemma
makes them carry the companion structures of the inverse isomorphisms, so that the θ-calculus of
Lemma 3.8 applies to them (`lem_theta_conjoint_cells`).

## Conventions (those of `Cattrace.DoubleCategory.Basic` and `Companion`)

`Sq f g M N` is the square with top `M`, bottom `N`, left `f`, right `g`; `vcomp α β hf hg` is "`α`
then `β`" over the boundary named by the proofs `hf : f ≫ f' = f''`, `hg : g ≫ g' = g''`; `unitSq f`
is `U_f`; `α ⊙ₘ β` the horizontal composite of squares; `gcomp` the vertical composite of globular
squares. A vertical isomorphism is Mathlib's `f : A ≅ B` in `D₀`, with `f.hom_inv_id :
f.hom ≫ f.inv = 𝟙 A` and `f.inv_hom_id : f.inv ≫ f.hom = 𝟙 B` as the boundary witnesses of the
two composites (the node: "over `(f⁻¹ ∘ f, f⁻¹ ∘ 1_B) = (1_A, f⁻¹)`" and "over `(f⁻¹, f ∘ f⁻¹) =
(f⁻¹, 1_B)`").

## The proofs

The two conjoint (resp. companion) structures are data, written out in full. (C1') and (C1) are the
node's step 2 (`vcomp_assoc`, `unitSq_comp` and (C1) of the given structure). (C2') and (C2) follow
the node's steps 3-7: the three-row interchange form of `X := ε' ⊙ₘ η'`, the composite `X` then
`(η ⊙ₘ ε) = Y ⊙ₘ 1_{U_B}` with `Y := ε` then `U_{f⁻¹}` then `η`, and `Y = 1_{f̂}`; the node proves
`Y = 1` through the uniqueness of θ (Lemma 3.8, `thetaHom_unique`), which `Cattrace.DoubleCategory.Theta`
provides; the proof here (`conjointOfIso_aux_eq_id`) is the same argument written directly, since it is
short: `Y = Y` then `(l_{f̂}⁻¹` then `(η ⊙ₘ ε)` then `r_{f̂})` by (C2), `Y` then `l_{f̂}⁻¹ = l_{f̂}⁻¹` then
`(U_{1_A} ⊙ₘ Y)` by the naturality of `l`, `(U_{1_A} ⊙ₘ Y)` then `(η ⊙ₘ ε) = η ⊙ₘ (Y` then `ε)` by the
interchange law, and `Y` then `ε = ε` by (C1) and `U_{f⁻¹}` then `U_f = U_{1_B}`. Nothing is `sorry`
in this module; the only axiom beyond the kernel's reaches it through
`Cattrace.DoubleCategory.UnitorsEqual` (imported by `Theta`), whose `leftUnitor_unit_eq_rightUnitor_unit`
is not used by the proofs below.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀] {A B : D₀}

/-- (C1') of `Companion.conjointOfIso` (the node's step 2): for a companion `(f̂, ε, η)` of the
isomorphism `f`, with `ε' := ε` then `U_{f⁻¹}` and `η' := U_{f⁻¹}` then `η`,
`η'` then `ε' = U_{f⁻¹}` then `(η` then `ε)` then `U_{f⁻¹}` (associativity of vertical composition)
`= U_{f⁻¹}` then `U_f` then `U_{f⁻¹}` ((C1) for `f̂`) `= U_{f⁻¹ ≫ f ≫ f⁻¹} = U_{f⁻¹}` (`U` a functor,
`unitSq_comp`, with `f.hom_inv_id` and `Category.comp_id`). Stated over the boundary `(f⁻¹, f⁻¹)`
with the witnesses the `Conjoint` structure uses. -/
theorem Companion.conjointOfIso_vcomp_eq (f : A ≅ B) (c : Companion f.hom) :
    vcomp (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id)
        (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
        (Category.comp_id f.inv) (Category.id_comp f.inv) = unitSq f.inv := by
  rw [vcomp_assoc (unitSq f.inv) c.η (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
      (Category.comp_id f.inv) f.inv_hom_id (Category.id_comp (𝟙 A)) f.hom_inv_id
      (Category.comp_id f.inv) (Category.id_comp f.inv) (Category.comp_id f.inv) (Category.comp_id f.inv)]
  rw [← vcomp_assoc c.η c.ε (unitSq f.inv) (Category.id_comp f.hom) (Category.comp_id f.hom)
      f.hom_inv_id (Category.id_comp f.inv) f.hom_inv_id f.hom_inv_id (Category.id_comp (𝟙 A)) f.hom_inv_id]
  rw [c.vcomp_eq, ← unitSq_comp f.hom_inv_id, ← unitSq_comp (Category.comp_id f.inv)]

/-- The node's step 6 for `Companion.conjointOfIso`: `Y := (ε` then `U_{f⁻¹})` then `η : f̂ → f̂` is the
identity square. Proof: by (C2), `l_{f̂}⁻¹` then `(η ⊙ₘ ε)` then `r_{f̂} = 1`, so `Y = Y` then `l_{f̂}⁻¹`
then `(η ⊙ₘ ε)` then `r_{f̂}`; by the naturality of `l` for the globular `Y`, `Y` then `l_{f̂}⁻¹ = l_{f̂}⁻¹`
then `(U_{1_A} ⊙ₘ Y)`; by the interchange law, `(U_{1_A} ⊙ₘ Y)` then `(η ⊙ₘ ε) = (U_{1_A}` then `η) ⊙ₘ
(Y` then `ε) = η ⊙ₘ ε`, because `Y` then `ε = ε` then `U_{f⁻¹}` then `(η` then `ε) = ε` then `U_{f⁻¹}` then
`U_f = ε` then `U_{1_B} = ε` ((C1) for `f̂`, `unitSq_comp`, `unitSq_id`). Hence `Y = l_{f̂}⁻¹` then
`(η ⊙ₘ ε)` then `r_{f̂} = 1_{f̂}`. (This is the uniqueness argument of Lemma 3.8, `thetaHom_unique` of
`Cattrace.DoubleCategory.Theta`, for the pair `(f̂, f̂)`, where `Y` satisfies (3.9) since `η` then `Y` then
`ε = U_f` then `U_{f⁻¹}` then `U_f = U_f`; it is written out because it is shorter than checking (3.9).) -/
theorem Companion.conjointOfIso_aux_eq_id (f : A ≅ B) (c : Companion f.hom) :
    vcomp (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv)) c.η
      (Category.id_comp (𝟙 A)) f.inv_hom_id = idSq c.hat := by
  set Y := vcomp (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv)) c.η
      (Category.id_comp (𝟙 A)) f.inv_hom_id with hY
  have h1 : gcomp (leftUnitor c.hat).inv (gcomp (hcompSq c.η c.ε) (rightUnitor c.hat).hom) =
      idSq c.hat := by
    rw [c.hcomp_eq, (rightUnitor c.hat).gcomp_inv_gcomp_hom, (leftUnitor c.hat).inv_hom_id]
  have h2 : gcomp (leftUnitor c.hat).inv (hcompSq (unitSq (𝟙 A)) Y) =
      gcomp Y (leftUnitor c.hat).inv :=
    (leftUnitor c.hat).inv_vcomp_eq_vcomp_inv (leftUnitor c.hat) (leftUnitor_naturality Y)
  have h3 : vcomp Y c.ε (Category.id_comp f.hom) (Category.id_comp (𝟙 B)) = c.ε := by
    rw [hY, vcomp_assoc (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv)) c.η c.ε
        (Category.id_comp (𝟙 A)) f.inv_hom_id (Category.id_comp f.hom) (Category.comp_id f.hom)
        (Category.id_comp f.hom) (Category.id_comp (𝟙 B)) (Category.id_comp f.hom) f.inv_hom_id,
      c.vcomp_eq,
      vcomp_assoc c.ε (unitSq f.inv) (unitSq f.hom) f.hom_inv_id (Category.id_comp f.inv)
        f.inv_hom_id f.inv_hom_id (Category.id_comp f.hom) f.inv_hom_id (Category.comp_id f.hom)
        (Category.id_comp (𝟙 B)),
      ← unitSq_comp f.inv_hom_id, unitSq_id, vcomp_id]
  calc Y = gcomp Y (gcomp (leftUnitor c.hat).inv (gcomp (hcompSq c.η c.ε) (rightUnitor c.hat).hom)) := by
        rw [h1, gcomp_id]
    _ = gcomp (gcomp (leftUnitor c.hat).inv (hcompSq (unitSq (𝟙 A)) Y))
          (gcomp (hcompSq c.η c.ε) (rightUnitor c.hat).hom) := by
        rw [← gcomp_assoc Y (leftUnitor c.hat).inv, ← h2]
    _ = gcomp (leftUnitor c.hat).inv (gcomp (gcomp (hcompSq (unitSq (𝟙 A)) Y) (hcompSq c.η c.ε))
          (rightUnitor c.hat).hom) := by
        simp only [gcomp_assoc]
    _ = gcomp (leftUnitor c.hat).inv (gcomp (hcompSq c.η c.ε) (rightUnitor c.hat).hom) := by
        rw [← hcompSq_vcomp_gcomp (unitSq (𝟙 A)) Y c.η c.ε (Category.id_comp f.hom), unitSq_id,
          id_vcomp, h3]
    _ = idSq c.hat := h1

/-- The node's steps 3-5 for `Companion.conjointOfIso`: `X` then `(η ⊙ₘ ε)` is the identity of
`f̂ ⊙ U_B`, where `X := ε' ⊙ₘ η'`. Proof: padding `ε' = (ε` then `U_{f⁻¹})` then `1_{U_A}` and `η' = 1_{U_B}`
then `(U_{f⁻¹}` then `η)`, the interchange law gives `X = (ε ⊙ₘ 1_{U_B})` then `(U_{f⁻¹} ⊙ₘ U_{f⁻¹})` then
`(1_{U_A} ⊙ₘ η)` (step 3); `(1_{U_A} ⊙ₘ η)` then `(η ⊙ₘ ε) = η ⊙ₘ (η` then `ε) = η ⊙ₘ U_f` (step 4); so `X`
then `(η ⊙ₘ ε) = ((ε` then `U_{f⁻¹})` then `η) ⊙ₘ (U_{f⁻¹}` then `U_f) = Y ⊙ₘ 1_{U_B}` (step 5), and `Y = 1`
by `conjointOfIso_aux_eq_id` (step 6). -/
theorem Companion.conjointOfIso_aux_gcomp_eq_id (f : A ≅ B) (c : Companion f.hom) :
    gcomp (hcompSq (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
        (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id))
      (hcompSq c.η c.ε) = idSq (c.hat ⊙ unit B) := by
  have hX : hcompSq (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
        (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id) =
      vcomp (vcomp (hcompSq c.ε (idSq (unit B))) (hcompSq (unitSq f.inv) (unitSq f.inv))
          f.hom_inv_id (Category.id_comp f.inv))
        (hcompSq (idSq (unit A)) c.η) (Category.comp_id (𝟙 A)) f.inv_hom_id := by
    rw [← hcompSq_vcomp c.ε (idSq (unit B)) (unitSq f.inv) (unitSq f.inv) f.hom_inv_id
        (Category.id_comp f.inv) (Category.id_comp f.inv),
      ← hcompSq_vcomp (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
        (vcomp (idSq (unit B)) (unitSq f.inv) (Category.id_comp f.inv) (Category.id_comp f.inv))
        (idSq (unit A)) c.η (Category.comp_id (𝟙 A)) (Category.comp_id f.inv) f.inv_hom_id,
      vcomp_id, id_vcomp]
  rw [hX]
  simp only [gcomp]
  rw [vcomp_assoc (vcomp (hcompSq c.ε (idSq (unit B))) (hcompSq (unitSq f.inv) (unitSq f.inv))
        f.hom_inv_id (Category.id_comp f.inv)) (hcompSq (idSq (unit A)) c.η) (hcompSq c.η c.ε)
      (Category.comp_id (𝟙 A)) f.inv_hom_id (Category.id_comp (𝟙 A)) (Category.comp_id f.hom)
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) f.inv_hom_id,
    ← hcompSq_vcomp (idSq (unit A)) c.η c.η c.ε (Category.id_comp (𝟙 A)) (Category.id_comp f.hom)
      (Category.comp_id f.hom),
    id_vcomp, c.vcomp_eq,
    ← hcompSq_vcomp c.ε (idSq (unit B)) (unitSq f.inv) (unitSq f.inv) f.hom_inv_id
      (Category.id_comp f.inv) (Category.id_comp f.inv),
    ← hcompSq_vcomp (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
      (vcomp (idSq (unit B)) (unitSq f.inv) (Category.id_comp f.inv) (Category.id_comp f.inv))
      c.η (unitSq f.hom) (Category.id_comp (𝟙 A)) f.inv_hom_id f.inv_hom_id,
    id_vcomp, ← unitSq_comp f.inv_hom_id, unitSq_id, Companion.conjointOfIso_aux_eq_id, hcompSq_id]

/-- (C2') of `Companion.conjointOfIso` (the node's steps 3-7): `ε' ⊙ₘ η' = r_{f̂}` then `l_{f̂}⁻¹`. By
`conjointOfIso_aux_gcomp_eq_id`, `X := ε' ⊙ₘ η'` then `(η ⊙ₘ ε)` is the identity, and `η ⊙ₘ ε = l_{f̂}`
then `r_{f̂}⁻¹` by (C2) for `f̂` (step 7); cancelling the globular isomorphisms gives `X = r_{f̂}` then
`l_{f̂}⁻¹`. -/
theorem Companion.conjointOfIso_hcomp_eq (f : A ≅ B) (c : Companion f.hom) :
    hcompSq (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
        (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id) =
      gcomp (rightUnitor c.hat).hom (leftUnitor c.hat).inv := by
  have key := Companion.conjointOfIso_aux_gcomp_eq_id f c
  rw [c.hcomp_eq, ← gcomp_assoc] at key
  have k2 : gcomp (hcompSq (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
      (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id)) (leftUnitor c.hat).hom =
      (rightUnitor c.hat).hom := by
    rw [← (rightUnitor c.hat).gcomp_inv_gcomp_hom (gcomp (hcompSq
      (vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv))
      (vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id)) (leftUnitor c.hat).hom),
      key, id_gcomp]
  exact (leftUnitor c.hat).eq_gcomp_inv_of_gcomp_hom_eq k2

/-- **Shulman, Lemma 3.20** (`shulman_symmetric_3_20`, lines 1109-1130): a companion `(f̂, ε, η)` of a
vertical isomorphism `f : A ≅ B` is a conjoint of `f⁻¹ : B ⟶ A`, with the same 1-cell `f̂ : A ⇸ B`
and the conjoint squares `ε' := ε` then `U_{f⁻¹} : f̂ → U_B → U_A` over `(f ≫ f⁻¹, 𝟙 B ≫ f⁻¹) =
(𝟙 A, f⁻¹)` and `η' := U_{f⁻¹}` then `η : U_B → U_A → f̂` over `(f⁻¹ ≫ 𝟙 A, f⁻¹ ≫ f) = (f⁻¹, 𝟙 B)`
(Shulman's two composites, lines 1114-1130, "exhibit `f̂` as a conjoint of `f⁻¹`"). (C1') is
`Companion.conjointOfIso_vcomp_eq`, (C2') is `Companion.conjointOfIso_hcomp_eq`. -/
def Companion.conjointOfIso (f : A ≅ B) (c : Companion f.hom) : Conjoint f.inv where
  check := c.hat
  ε' := vcomp c.ε (unitSq f.inv) f.hom_inv_id (Category.id_comp f.inv)
  η' := vcomp (unitSq f.inv) c.η (Category.comp_id f.inv) f.inv_hom_id
  vcomp_eq := Companion.conjointOfIso_vcomp_eq f c
  hcomp_eq := Companion.conjointOfIso_hcomp_eq f c

/-- (C1) of `Conjoint.companionOfIso` (the dual of the node's step 2): for a conjoint `(f̌, ε', η')` of
the isomorphism `f`, with `ε := ε'` then `U_{f⁻¹}` and `η := U_{f⁻¹}` then `η'`,
`η` then `ε = U_{f⁻¹}` then `(η'` then `ε')` then `U_{f⁻¹} = U_{f⁻¹}` then `U_f` then `U_{f⁻¹} = U_{f⁻¹}`
(`vcomp_assoc`, (C1') for `f̌`, `unitSq_comp`), over the boundary `(f⁻¹, f⁻¹)` with the witnesses the
`Companion` structure uses. -/
theorem Conjoint.companionOfIso_vcomp_eq (f : A ≅ B) (c : Conjoint f.hom) :
    vcomp (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
        (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)
        (Category.id_comp f.inv) (Category.comp_id f.inv) = unitSq f.inv := by
  rw [vcomp_assoc (unitSq f.inv) c.η' (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)
      f.inv_hom_id (Category.comp_id f.inv) f.hom_inv_id (Category.id_comp (𝟙 A))
      (Category.id_comp f.inv) (Category.comp_id f.inv) (Category.comp_id f.inv) (Category.comp_id f.inv)]
  rw [← vcomp_assoc c.η' c.ε' (unitSq f.inv) (Category.comp_id f.hom) (Category.id_comp f.hom)
      (Category.id_comp f.inv) f.hom_inv_id f.hom_inv_id f.hom_inv_id f.hom_inv_id (Category.id_comp (𝟙 A))]
  rw [c.vcomp_eq, ← unitSq_comp f.hom_inv_id, ← unitSq_comp (Category.comp_id f.inv)]

/-- The dual of `Companion.conjointOfIso_aux_eq_id` (the node's step 6 in `D^{h·op}`):
`Y' := (ε'` then `U_{f⁻¹})` then `η' : f̌ → f̌` is the identity square. Proof: by (C2'), `r_{f̌}⁻¹` then
`(ε' ⊙ₘ η')` then `l_{f̌} = 1`; `Y'` then `r_{f̌}⁻¹ = r_{f̌}⁻¹` then `(Y' ⊙ₘ U_{1_A})` by the naturality of `r`;
`(Y' ⊙ₘ U_{1_A})` then `(ε' ⊙ₘ η') = (Y'` then `ε') ⊙ₘ (U_{1_A}` then `η') = ε' ⊙ₘ η'` by the interchange law,
since `Y'` then `ε' = ε'` then `U_{f⁻¹}` then `(η'` then `ε') = ε'` then `U_{f⁻¹}` then `U_f = ε'` ((C1'),
`unitSq_comp`, `unitSq_id`). Hence `Y' = r_{f̌}⁻¹` then `(ε' ⊙ₘ η')` then `l_{f̌} = 1_{f̌}`. -/
theorem Conjoint.companionOfIso_aux_eq_id (f : A ≅ B) (c : Conjoint f.hom) :
    vcomp (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id) c.η'
      f.inv_hom_id (Category.id_comp (𝟙 A)) = idSq c.check := by
  set Y := vcomp (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id) c.η'
      f.inv_hom_id (Category.id_comp (𝟙 A)) with hY
  have h1 : gcomp (rightUnitor c.check).inv (gcomp (hcompSq c.ε' c.η') (leftUnitor c.check).hom) =
      idSq c.check := by
    rw [c.hcomp_eq, (leftUnitor c.check).gcomp_inv_gcomp_hom, (rightUnitor c.check).inv_hom_id]
  have h2 : gcomp (rightUnitor c.check).inv (hcompSq Y (unitSq (𝟙 A))) =
      gcomp Y (rightUnitor c.check).inv :=
    (rightUnitor c.check).inv_vcomp_eq_vcomp_inv (rightUnitor c.check) (rightUnitor_naturality Y)
  have h3 : vcomp Y c.ε' (Category.id_comp (𝟙 B)) (Category.id_comp f.hom) = c.ε' := by
    rw [hY, vcomp_assoc (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id) c.η' c.ε'
        f.inv_hom_id (Category.id_comp (𝟙 A)) (Category.comp_id f.hom) (Category.id_comp f.hom)
        (Category.id_comp (𝟙 B)) (Category.id_comp f.hom) f.inv_hom_id (Category.id_comp f.hom),
      c.vcomp_eq,
      vcomp_assoc c.ε' (unitSq f.inv) (unitSq f.hom) (Category.id_comp f.inv) f.hom_inv_id
        f.inv_hom_id f.inv_hom_id f.inv_hom_id (Category.id_comp f.hom) (Category.id_comp (𝟙 B))
        (Category.comp_id f.hom),
      ← unitSq_comp f.inv_hom_id, unitSq_id, vcomp_id]
  calc Y = gcomp Y (gcomp (rightUnitor c.check).inv
            (gcomp (hcompSq c.ε' c.η') (leftUnitor c.check).hom)) := by
        rw [h1, gcomp_id]
    _ = gcomp (gcomp (rightUnitor c.check).inv (hcompSq Y (unitSq (𝟙 A))))
          (gcomp (hcompSq c.ε' c.η') (leftUnitor c.check).hom) := by
        rw [← gcomp_assoc Y (rightUnitor c.check).inv, ← h2]
    _ = gcomp (rightUnitor c.check).inv (gcomp (gcomp (hcompSq Y (unitSq (𝟙 A))) (hcompSq c.ε' c.η'))
          (leftUnitor c.check).hom) := by
        simp only [gcomp_assoc]
    _ = gcomp (rightUnitor c.check).inv (gcomp (hcompSq c.ε' c.η') (leftUnitor c.check).hom) := by
        rw [← hcompSq_vcomp_gcomp Y (unitSq (𝟙 A)) c.ε' c.η' (Category.id_comp f.hom), unitSq_id,
          id_vcomp, h3]
    _ = idSq c.check := h1

/-- The dual of `Companion.conjointOfIso_aux_gcomp_eq_id` (the node's steps 3-5 in `D^{h·op}`):
`X' := η ⊙ₘ ε` then `(ε' ⊙ₘ η')` is the identity of `U_B ⊙ f̌`, where `η := U_{f⁻¹}` then `η'` and `ε := ε'`
then `U_{f⁻¹}`. Proof: the three-row interchange form `X' = (1_{U_B} ⊙ₘ ε')` then `(U_{f⁻¹} ⊙ₘ U_{f⁻¹})` then
`(η' ⊙ₘ 1_{U_A})`; `(η' ⊙ₘ 1_{U_A})` then `(ε' ⊙ₘ η') = (η'` then `ε') ⊙ₘ η' = U_f ⊙ₘ η'`; so `X'` then
`(ε' ⊙ₘ η') = (U_{f⁻¹}` then `U_f) ⊙ₘ ((ε'` then `U_{f⁻¹})` then `η') = 1_{U_B} ⊙ₘ Y'`, and `Y' = 1` by
`companionOfIso_aux_eq_id`. -/
theorem Conjoint.companionOfIso_aux_gcomp_eq_id (f : A ≅ B) (c : Conjoint f.hom) :
    gcomp (hcompSq (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
        (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id))
      (hcompSq c.ε' c.η') = idSq (unit B ⊙ c.check) := by
  have hX : hcompSq (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
        (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id) =
      vcomp (vcomp (hcompSq (idSq (unit B)) c.ε') (hcompSq (unitSq f.inv) (unitSq f.inv))
          (Category.id_comp f.inv) f.hom_inv_id)
        (hcompSq c.η' (idSq (unit A))) f.inv_hom_id (Category.comp_id (𝟙 A)) := by
    rw [← hcompSq_vcomp (idSq (unit B)) c.ε' (unitSq f.inv) (unitSq f.inv) (Category.id_comp f.inv)
        (Category.id_comp f.inv) f.hom_inv_id,
      ← hcompSq_vcomp (vcomp (idSq (unit B)) (unitSq f.inv) (Category.id_comp f.inv) (Category.id_comp f.inv))
        (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)
        c.η' (idSq (unit A)) f.inv_hom_id (Category.comp_id f.inv) (Category.comp_id (𝟙 A)),
      id_vcomp, vcomp_id]
  rw [hX]
  simp only [gcomp]
  rw [vcomp_assoc (vcomp (hcompSq (idSq (unit B)) c.ε') (hcompSq (unitSq f.inv) (unitSq f.inv))
        (Category.id_comp f.inv) f.hom_inv_id) (hcompSq c.η' (idSq (unit A))) (hcompSq c.ε' c.η')
      f.inv_hom_id (Category.comp_id (𝟙 A)) (Category.comp_id f.hom) (Category.id_comp (𝟙 A))
      (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) f.inv_hom_id (Category.id_comp (𝟙 A)),
    ← hcompSq_vcomp c.η' (idSq (unit A)) c.ε' c.η' (Category.comp_id f.hom) (Category.id_comp f.hom)
      (Category.id_comp (𝟙 A)),
    c.vcomp_eq, id_vcomp,
    ← hcompSq_vcomp (idSq (unit B)) c.ε' (unitSq f.inv) (unitSq f.inv) (Category.id_comp f.inv)
      (Category.id_comp f.inv) f.hom_inv_id,
    ← hcompSq_vcomp (vcomp (idSq (unit B)) (unitSq f.inv) (Category.id_comp f.inv) (Category.id_comp f.inv))
      (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)
      (unitSq f.hom) c.η' f.inv_hom_id f.inv_hom_id (Category.id_comp (𝟙 A)),
    id_vcomp, ← unitSq_comp f.inv_hom_id, unitSq_id, Conjoint.companionOfIso_aux_eq_id, hcompSq_id]

/-- (C2) of `Conjoint.companionOfIso` (the dual of the node's steps 3-7): `η ⊙ₘ ε = l_{f̌}` then `r_{f̌}⁻¹`.
By `companionOfIso_aux_gcomp_eq_id`, `X' := η ⊙ₘ ε` then `(ε' ⊙ₘ η')` is the identity, and `ε' ⊙ₘ η' = r_{f̌}`
then `l_{f̌}⁻¹` by (C2') for `f̌`; cancelling the globular isomorphisms gives `X' = l_{f̌}` then `r_{f̌}⁻¹`. -/
theorem Conjoint.companionOfIso_hcomp_eq (f : A ≅ B) (c : Conjoint f.hom) :
    hcompSq (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
        (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id) =
      gcomp (leftUnitor c.check).hom (rightUnitor c.check).inv := by
  have key := Conjoint.companionOfIso_aux_gcomp_eq_id f c
  rw [c.hcomp_eq, ← gcomp_assoc] at key
  have k2 : gcomp (hcompSq (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
      (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)) (rightUnitor c.check).hom =
      (leftUnitor c.check).hom := by
    rw [← (leftUnitor c.check).gcomp_inv_gcomp_hom (gcomp (hcompSq
      (vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv))
      (vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id)) (rightUnitor c.check).hom),
      key, id_gcomp]
  exact (rightUnitor c.check).eq_gcomp_inv_of_gcomp_hom_eq k2

/-- **Shulman, Lemma 3.20, dual form** (`shulman_symmetric_3_20`, last sentence; Shulman line 702): a
conjoint `(f̌, ε', η')` of a vertical isomorphism `f : A ≅ B` is a companion of `f⁻¹ : B ⟶ A`, with the
same 1-cell `f̌ : B ⇸ A` and the companion squares `ε := ε'` then `U_{f⁻¹} : f̌ → U_B → U_A` over
`(𝟙 B ≫ f⁻¹, f ≫ f⁻¹) = (f⁻¹, 𝟙 A)` and `η := U_{f⁻¹}` then `η' : U_B → U_A → f̌` over
`(f⁻¹ ≫ f, f⁻¹ ≫ 𝟙 A) = (𝟙 B, f⁻¹)`. In a fibrant double category this is "the inverse companion
structure" on the chosen conjoint of an isomorphism (the node), to which the θ-calculus applies. (C1) is
`Conjoint.companionOfIso_vcomp_eq`, (C2) is `Conjoint.companionOfIso_hcomp_eq`. -/
def Conjoint.companionOfIso (f : A ≅ B) (c : Conjoint f.hom) : Companion f.inv where
  hat := c.check
  ε := vcomp c.ε' (unitSq f.inv) (Category.id_comp f.inv) f.hom_inv_id
  η := vcomp (unitSq f.inv) c.η' f.inv_hom_id (Category.comp_id f.inv)
  vcomp_eq := Conjoint.companionOfIso_vcomp_eq f c
  hcomp_eq := Conjoint.companionOfIso_hcomp_eq f c

end Cattrace.DoubleCategory
