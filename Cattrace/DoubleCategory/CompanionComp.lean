import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.Horizontal
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence

/-!
# Composites of companions

DAG node `shulman_symmetric_3_13`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.13
(`thm:comp-compose`, statement lines 830-834, proof lines 835-860): if `f : A → B` has a companion
`f̂` and `g : B → C` has a companion `ĝ`, then `ĝ ⊙ f̂` (his order; `f̂ ⊙ ĝ : A ⇸ C` in the diagrammatic
order of this library) is a companion of `g f`, with the defining 2-morphisms the two pastings of
lines 837-846 (`ε`) and 847-856 (`η`): "It is easy to verify that these satisfy (3.2), using the
interchange law for `⊙` and `∘` in a double category." The companion structure so obtained is "the
composite companion structure" of the later nodes (`shulman_symmetric_3_14`, `3_15`, `3_17`, `3_19`,
`3_21`, `4_6`, `4_9`, `lem_theta_assoc`, `lem_theta_tensorator`, `lem_theta_conjoint_cells`,
`lem_hat_coherence`, `shulman_symmetric_5_1`).

The bicategorical analogue in Mathlib is `CategoryTheory.Bicategory.Adjunction.comp` (composition
of adjunctions, whose triangle identities are proved by `whisker_exchange` and `bicategory`); a
companion relates a vertical to a horizontal 1-cell and Mathlib has no double categories, so nothing
is reused.

## Conventions (those of `Cattrace.DoubleCategory.Basic` and `Companion`)

* `Sq f g M N` is the square with top `M`, bottom `N`, left `f`, right `g`; `vcomp α β hf hg` the
  vertical composite "`α` then `β`" over the boundary named by the proofs `hf`, `hg`; `α ⊙ₘ β` the
  horizontal composite of squares and `M ⊙ N` that of 1-cells, both in diagrammatic order.
* Shulman suppresses the unit isomorphisms of `⊙` (his convention of pretending that double
  categories are strict, Remark 3.3, lines 604-608); the node restores them: `ε` ends with
  `l_{U_C} : U_C ⊙ U_C ≅ U_C` and `η` begins with `l_{U_A}⁻¹ : U_A ≅ U_A ⊙ U_A` (`l_U = r_U`, so the
  right unitors give the same squares).
* The two equations (C1), (C2) of the composite structure are the named theorems
  `Companion.comp_vcomp_eq`, `Companion.comp_hcomp_eq`, which the definition `Companion.comp` refers
  to (`AGENTS.md` §5: a proof a definition needs is a named theorem of its own).

## Proof (the node's steps, `dag/nodes/shulman_symmetric_3_13.json`)

1. *Boundaries.* `ε_f ⊙ₘ 1_ĝ` lies over `(f, 𝟙 C)`, `U_g ⊙ₘ ε_g` over `(g, 𝟙 C)`, their vertical
   composite over `(f ≫ g, 𝟙 C)`, and `l_{U_C}` keeps that boundary: `ε : f̂ ⊙ ĝ → U_C` over
   `(f ≫ g, 𝟙 C)`. Likewise `η_f ⊙ₘ U_f` over `(𝟙 A, f)`, `1_f̂ ⊙ₘ η_g` over `(𝟙 A, g)`, with `l_{U_A}⁻¹`
   in front: `η : U_A → f̂ ⊙ ĝ` over `(𝟙 A, f ≫ g)`.
2. *(C1).* `η` then `ε` `= l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1_f̂ ⊙ₘ η_g)` then `(ε_f ⊙ₘ 1_ĝ)` then
   `(U_g ⊙ₘ ε_g)` then `l_{U_C}`. By the interchange law (`DoubleCategory.hcompSq_vcomp`) the four
   middle squares are `(η_f` then `ε_f` then `U_g) ⊙ₘ (U_f` then `η_g` then `ε_g)` (the middle
   boundaries agree row by row: `f = f`, `𝟙 B = 𝟙 B`, `g = g`), which is `U_{f ≫ g} ⊙ₘ U_{f ≫ g}` by
   (C1) for `f̂` and for `ĝ` and the functoriality of `U` (`unitSq_comp`). Then
   `l_{U_A}⁻¹` then `(U_{f ≫ g} ⊙ₘ U_{f ≫ g})` then `l_{U_C}` `= l_{U_A}⁻¹` then `l_{U_A}` then `U_{f ≫ g}`
   `= U_{f ≫ g}` by the naturality of `l` with respect to the non-globular square `U_{f ≫ g}`
   (`leftUnitor_naturality`). Proved below (`comp_vcomp_eq`).
3. *(C2), alignment.* `η ⊙ₘ ε : U_A ⊙ (f̂ ⊙ ĝ) → (f̂ ⊙ ĝ) ⊙ U_C` is globular. The interchange law
   does not apply to the three-row forms of `η` and `ε` directly (middle boundaries `(𝟙 A, f, g)`
   against `(f, g, 𝟙 C)`); padding each with an identity square to four rows gives
   `η ⊙ₘ ε = R1` then `R2` then `R3` then `R4` with `R1 = l_{U_A}⁻¹ ⊙ₘ 1_{f̂ ⊙ ĝ}`,
   `R2 = (η_f ⊙ₘ U_f) ⊙ₘ (ε_f ⊙ₘ 1_ĝ)`, `R3 = (1_f̂ ⊙ₘ η_g) ⊙ₘ (U_g ⊙ₘ ε_g)`, `R4 = 1_{f̂ ⊙ ĝ} ⊙ₘ l_{U_C}`,
   all globular (Shulman's 2-by-4 pasting of Lemma 3.14, lines 869-886, with the unitors restored).
4. *`R2`.* By the naturality of `a` and of `l` with respect to all squares (`associator_naturality`,
   `leftUnitor_naturality` at `ε_f`: `U_f ⊙ₘ ε_f = l_f̂` then `ε_f` then `l_{U_B}⁻¹`), the interchange
   law with identity squares and (C2) for `f̂`, `R2` is a composite of associators, unitors, their
   inverses and whiskerings from `(U_A ⊙ U_A) ⊙ (f̂ ⊙ ĝ)` to `(f̂ ⊙ U_B) ⊙ (U_B ⊙ ĝ)`.
5. *`R3`.* Likewise, with `rightUnitor_naturality` at `η_g` (`η_g ⊙ₘ U_g = r_{U_B}` then `η_g` then
   `r_ĝ⁻¹`) and (C2) for `ĝ`.
6. *Conclusion.* `R1`, `R4` are whiskered unitors, so `η ⊙ₘ ε` is a 2-cell of the horizontal
   bicategory `H(D)` (node `def_horizontal_bicategory`, `Cattrace.DoubleCategory.Horizontal`) built
   from the structural isomorphisms alone, as is `l_{f̂ ⊙ ĝ}` then `r_{f̂ ⊙ ĝ}⁻¹`; by the coherence
   theorem for bicategories (`CategoryTheory.FreeBicategory.locally_thin`, Mathlib's
   `bicategory_coherence`) they are equal (`comp_hcomp_eq`, proved by exactly these steps, the coherence step by Mathlib's
   `bicategory_coherence` on `H(D)` through the `rfl` definitions of `Cattrace.DoubleCategory.Horizontal`).
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

/-- The structural identity behind (C2) of Lemma 3.13, in any bicategory. -/
private theorem comp_hcomp_coherence {B : Type u} [Bicategory.{w, v'} B] {a b c : B} (M : a ⟶ b)
    (N : b ⟶ c) :
    ((Bicategory.whiskerRight (Bicategory.leftUnitor (𝟙 a)).inv (M ≫ N) ≫
      (((Bicategory.associator (𝟙 a) (𝟙 a) (M ≫ N)).hom ≫
        ((Bicategory.whiskerLeft (𝟙 a) (Bicategory.leftUnitor (M ≫ N)).hom ≫
          ((Bicategory.associator (𝟙 a) M N).inv ≫
            (Bicategory.whiskerRight ((Bicategory.leftUnitor M).hom ≫ (Bicategory.rightUnitor M).inv) N ≫
              (Bicategory.associator M (𝟙 b) N).hom))) ≫
          Bicategory.whiskerLeft M (Bicategory.leftUnitor (𝟙 b ≫ N)).inv)) ≫
        (Bicategory.associator M (𝟙 b) (𝟙 b ≫ N)).inv)) ≫
      (((Bicategory.associator M (𝟙 b) (𝟙 b ≫ N)).hom ≫
        Bicategory.whiskerLeft M
          ((Bicategory.associator (𝟙 b) (𝟙 b) N).inv ≫
            (((Bicategory.whiskerRight (Bicategory.rightUnitor (𝟙 b)).hom N ≫
                ((Bicategory.leftUnitor N).hom ≫ (Bicategory.rightUnitor N).inv)) ≫
              Bicategory.whiskerRight (Bicategory.rightUnitor N).inv (𝟙 c)) ≫
              (Bicategory.associator N (𝟙 c) (𝟙 c)).hom))) ≫
        (Bicategory.associator M N (𝟙 c ≫ 𝟙 c)).inv)) ≫
      Bicategory.whiskerLeft (M ≫ N) (Bicategory.leftUnitor (𝟙 c)).hom =
    (Bicategory.leftUnitor (M ≫ N)).hom ≫ (Bicategory.rightUnitor (M ≫ N)).inv := by
  bicategory_coherence

/-- The structural identity behind (C2') of Lemma 3.13 for conjoints, in any bicategory (the mirror of
`comp_hcomp_coherence`). -/
private theorem comp_hcomp_coherence' {B : Type u} [Bicategory.{w, v'} B] {a b c : B} (M : c ⟶ b)
    (N : b ⟶ a) :
    ((Bicategory.whiskerLeft (M ≫ N) (Bicategory.rightUnitor (𝟙 a)).inv ≫
      (((Bicategory.associator M N (𝟙 a ≫ 𝟙 a)).hom ≫
        Bicategory.whiskerLeft M
          ((Bicategory.associator N (𝟙 a) (𝟙 a)).inv ≫
            (((Bicategory.whiskerRight (Bicategory.rightUnitor N).hom (𝟙 a) ≫
                ((Bicategory.rightUnitor N).hom ≫ (Bicategory.leftUnitor N).inv)) ≫
              Bicategory.whiskerRight (Bicategory.rightUnitor (𝟙 b)).inv N) ≫
              (Bicategory.associator (𝟙 b) (𝟙 b) N).hom))) ≫
        (Bicategory.associator M (𝟙 b) (𝟙 b ≫ N)).inv)) ≫
      (((Bicategory.associator M (𝟙 b) (𝟙 b ≫ N)).hom ≫
        ((Bicategory.whiskerLeft M (Bicategory.leftUnitor (𝟙 b ≫ N)).hom ≫
          ((Bicategory.associator M (𝟙 b) N).inv ≫
            (Bicategory.whiskerRight ((Bicategory.rightUnitor M).hom ≫ (Bicategory.leftUnitor M).inv) N ≫
              (Bicategory.associator (𝟙 c) M N).hom))) ≫
          Bicategory.whiskerLeft (𝟙 c) (Bicategory.leftUnitor (M ≫ N)).inv)) ≫
        (Bicategory.associator (𝟙 c) (𝟙 c) (M ≫ N)).inv)) ≫
      Bicategory.whiskerRight (Bicategory.rightUnitor (𝟙 c)).hom (M ≫ N) =
    (Bicategory.rightUnitor (M ≫ N)).hom ≫ (Bicategory.leftUnitor (M ≫ N)).inv := by
  bicategory_coherence

namespace Companion

variable {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C} (c : Companion f) (d : Companion g)

/-- The square `ε` of the composite companion structure on `f̂ ⊙ ĝ` (Shulman, proof of Lemma 3.13,
the first pasting, lines 837-846): `(ε_f ⊙ₘ 1_ĝ)` then `(U_g ⊙ₘ ε_g)` then `l_{U_C}`, a square
`f̂ ⊙ ĝ → U_B ⊙ ĝ → U_C ⊙ U_C → U_C` over `(f ≫ g, 𝟙 C)`. -/
def compEps : Sq (f ≫ g) (𝟙 C) (c.hat ⊙ d.hat) (unit C) :=
  vcomp (vcomp (hcompSq c.ε (idSq d.hat)) (hcompSq (unitSq g) d.ε) rfl (Category.id_comp (𝟙 C)))
    (leftUnitor (unit C)).hom (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 C))

/-- The square `η` of the composite companion structure on `f̂ ⊙ ĝ` (Shulman, proof of Lemma 3.13,
the second pasting, lines 847-856): `l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1_f̂ ⊙ₘ η_g)`, a square
`U_A → U_A ⊙ U_A → f̂ ⊙ U_B → f̂ ⊙ ĝ` over `(𝟙 A, f ≫ g)`. -/
def compEta : Sq (𝟙 A) (f ≫ g) (unit A) (c.hat ⊙ d.hat) :=
  vcomp (leftUnitor (unit A)).inv
    (vcomp (hcompSq c.η (unitSq f)) (hcompSq (idSq c.hat) d.η) (Category.id_comp (𝟙 A)) rfl)
    (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g))

/-- The four middle squares of `η` then `ε` (step 2 of the node): `(η_f ⊙ₘ U_f)` then `(1_f̂ ⊙ₘ η_g)`
then `(ε_f ⊙ₘ 1_ĝ)` then `(U_g ⊙ₘ ε_g)` is `U_{f ≫ g} ⊙ₘ U_{f ≫ g}`, by the interchange law applied
to the two columns (`η_f` then `ε_f` then `U_g` and `U_f` then `η_g` then `ε_g`), (C1) for `f̂` and `ĝ`
and the functoriality of `U`. -/
theorem compEta_compEps_middle :
    vcomp (vcomp (hcompSq c.η (unitSq f)) (hcompSq (idSq c.hat) d.η) (Category.id_comp (𝟙 A)) rfl)
        (vcomp (hcompSq c.ε (idSq d.hat)) (hcompSq (unitSq g) d.ε) rfl (Category.id_comp (𝟙 C)))
        (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g)) =
      hcompSq (unitSq (f ≫ g)) (unitSq (f ≫ g)) := by
  -- the two rows of `η`: `(η_f then 1_f̂) ⊙ₘ (U_f then η_g) = η_f ⊙ₘ (U_f then η_g)`
  rw [← DoubleCategory.hcompSq_vcomp c.η (unitSq f) (idSq c.hat) d.η (Category.id_comp (𝟙 A))
    (Category.comp_id f) rfl, DoubleCategory.vcomp_id]
  -- the two rows of `ε`: `(ε_f then U_g) ⊙ₘ (1_ĝ then ε_g) = (ε_f then U_g) ⊙ₘ ε_g`
  rw [← DoubleCategory.hcompSq_vcomp c.ε (idSq d.hat) (unitSq g) d.ε rfl (Category.id_comp g)
    (Category.id_comp (𝟙 C)), DoubleCategory.id_vcomp]
  -- the two columns
  rw [← DoubleCategory.hcompSq_vcomp c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)
    (vcomp c.ε (unitSq g) rfl (Category.id_comp g)) d.ε (Category.id_comp (f ≫ g)) rfl
    (Category.comp_id (f ≫ g))]
  -- left column: `η_f then (ε_f then U_g) = (η_f then ε_f) then U_g = U_f then U_g = U_{f ≫ g}`
  rw [← DoubleCategory.vcomp_assoc c.η c.ε (unitSq g) (Category.id_comp f) (Category.comp_id f) rfl
    (Category.id_comp g) rfl rfl (Category.id_comp (f ≫ g)) rfl, c.vcomp_eq]
  -- right column: `(U_f then η_g) then ε_g = U_f then (η_g then ε_g) = U_f then U_g = U_{f ≫ g}`
  rw [DoubleCategory.vcomp_assoc (unitSq f) d.η d.ε (Category.comp_id f) rfl (Category.id_comp g)
    (Category.comp_id g) rfl (Category.comp_id (f ≫ g)) rfl rfl, d.vcomp_eq]
  rw [← DoubleCategory.unitSq_comp (rfl : f ≫ g = f ≫ g)]

/-- (C1) for the composite structure (Shulman, Lemma 3.13, "it is easy to verify that these satisfy
(3.2), using the interchange law"; the node's step 2): `η` then `ε` is `U_{f ≫ g}`, over the boundary
`(f ≫ g, f ≫ g)` given by the unit laws of `D₀`. Proof: reassociate to `l_{U_A}⁻¹` then
`(middle` then `l_{U_C})`; the middle is `U_{f ≫ g} ⊙ₘ U_{f ≫ g}` (`compEta_compEps_middle`); then
`(U_{f ≫ g} ⊙ₘ U_{f ≫ g})` then `l_{U_C}` `= l_{U_A}` then `U_{f ≫ g}` by the naturality of `l` at the
square `U_{f ≫ g}` (`leftUnitor_naturality`), and `l_{U_A}⁻¹` then `l_{U_A}` cancels. -/
theorem comp_vcomp_eq :
    vcomp (c.compEta d) (c.compEps d) (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g)) =
      unitSq (f ≫ g) := by
  unfold compEta compEps
  -- `l⁻¹ then (middle₁ then (middle₂ then l))`
  rw [DoubleCategory.vcomp_assoc (leftUnitor (unit A)).inv _ _ (Category.id_comp (𝟙 A))
    (Category.id_comp (f ≫ g)) (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g))
    (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g))
    (Category.id_comp (f ≫ g))]
  -- `l⁻¹ then ((middle₁ then middle₂) then l)`
  rw [← DoubleCategory.vcomp_assoc _ _ (leftUnitor (unit C)).hom (Category.id_comp (f ≫ g))
    (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 C))
    (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g))
    (Category.comp_id (f ≫ g))]
  rw [c.compEta_compEps_middle d, DoubleCategory.leftUnitor_naturality (unitSq (f ≫ g))]
  exact (leftUnitor (unit A)).inv_vcomp_hom_vcomp (unitSq (f ≫ g))

/-- The padded interchange (the node's step 3): `η ⊙ₘ ε = R1` then `R2` then `R3` then `R4`, after padding
`η` and `ε` to four rows with the middle boundaries `(𝟙 A, f, g, 𝟙 C)` by identity squares. -/
private theorem hcompSq_compEta_compEps :
    hcompSq (c.compEta d) (c.compEps d) =
      vcomp (vcomp (vcomp (hcompSq (leftUnitor (unit A)).inv (idSq (c.hat ⊙ d.hat)))
            (hcompSq (hcompSq c.η (unitSq f)) (hcompSq c.ε (idSq d.hat)))
            (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 C)))
          (hcompSq (hcompSq (idSq c.hat) d.η) (hcompSq (unitSq g) d.ε))
          (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 C)))
        (hcompSq (idSq (c.hat ⊙ d.hat)) (leftUnitor (unit C)).hom)
        (Category.comp_id (𝟙 A)) (Category.id_comp (𝟙 C)) := by
  unfold compEta compEps
  rw [← DoubleCategory.vcomp_assoc (leftUnitor (unit A)).inv (hcompSq c.η (unitSq f))
    (hcompSq (idSq c.hat) d.η) (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A))
    rfl (Category.id_comp (𝟙 A)) rfl (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g))]
  rw [← DoubleCategory.vcomp_id (vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c.η (unitSq f))
    (Category.id_comp (𝟙 A)) (Category.id_comp f)) (hcompSq (idSq c.hat) d.η)
    (Category.id_comp (𝟙 A)) rfl)]
  conv_lhs => rw [← DoubleCategory.id_vcomp (hcompSq c.ε (idSq d.hat))]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c.η (unitSq f))
    (Category.id_comp (𝟙 A)) (Category.id_comp f)) (hcompSq (idSq c.hat) d.η)
    (Category.id_comp (𝟙 A)) rfl)
    (vcomp (vcomp (idSq (c.hat ⊙ d.hat)) (hcompSq c.ε (idSq d.hat)) (Category.id_comp f)
      (Category.id_comp (𝟙 C))) (hcompSq (unitSq g) d.ε) rfl (Category.id_comp (𝟙 C)))
    (idSq (c.hat ⊙ d.hat)) (leftUnitor (unit C)).hom (Category.comp_id (𝟙 A))
    (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 C))]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c.η (unitSq f))
    (Category.id_comp (𝟙 A)) (Category.id_comp f))
    (vcomp (idSq (c.hat ⊙ d.hat)) (hcompSq c.ε (idSq d.hat)) (Category.id_comp f)
      (Category.id_comp (𝟙 C))) (hcompSq (idSq c.hat) d.η) (hcompSq (unitSq g) d.ε)
    (Category.id_comp (𝟙 A)) rfl (Category.id_comp (𝟙 C))]
  rw [DoubleCategory.hcompSq_vcomp (leftUnitor (unit A)).inv (idSq (c.hat ⊙ d.hat))
    (hcompSq c.η (unitSq f)) (hcompSq c.ε (idSq d.hat)) (Category.id_comp (𝟙 A)) (Category.id_comp f)
    (Category.id_comp (𝟙 C))]

/-- `R2 = (η_f ⊙ₘ U_f) ⊙ₘ (ε_f ⊙ₘ 1_ĝ)` as a composite of structural cells (the node's step 4): the
naturality of `a` at `(η_f, U_f, ε_f ⊙ₘ 1_ĝ)` and at `(η_f, ε_f, 1_ĝ)`, the naturality of `l` at the square
`ε_f ⊙ₘ 1_ĝ`, the interchange law with identity squares, and (C2) for `f̂`. -/
private theorem hcompSq_eta_unit_eps_id :
    hcompSq (hcompSq c.η (unitSq f)) (hcompSq c.ε (idSq d.hat)) =
      gcomp (gcomp (associator (unit A) (unit A) (c.hat ⊙ d.hat)).hom
        (vcomp (vcomp (hcompSq (idSq (unit A)) (leftUnitor (c.hat ⊙ d.hat)).hom)
          (vcomp (associator (unit A) c.hat d.hat).inv
            (vcomp (hcompSq (gcomp (leftUnitor c.hat).hom (rightUnitor c.hat).inv) (idSq d.hat))
              (associator c.hat (unit B) d.hat).hom (Category.comp_id (𝟙 A)) (Category.comp_id (𝟙 C)))
            (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 C)))
          (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 C)))
          (hcompSq (idSq c.hat) (leftUnitor (unit B ⊙ d.hat)).inv)
          (Category.comp_id (𝟙 A)) (Category.comp_id (𝟙 C))))
        (associator c.hat (unit B) (unit B ⊙ d.hat)).inv := by
  have e2 : hcompSq (unitSq f) (hcompSq c.ε (idSq d.hat)) =
      vcomp (vcomp (leftUnitor (c.hat ⊙ d.hat)).hom (hcompSq c.ε (idSq d.hat))
          (Category.id_comp f) (Category.id_comp (𝟙 C)))
        (leftUnitor (unit B ⊙ d.hat)).inv (Category.comp_id f) (Category.comp_id (𝟙 C)) := by
    rw [← DoubleCategory.leftUnitor_naturality (hcompSq c.ε (idSq d.hat))]
    exact ((leftUnitor (unit B ⊙ d.hat)).vcomp_hom_vcomp_inv _).symm
  have e3 : hcompSq c.η (hcompSq c.ε (idSq d.hat)) =
      vcomp (associator (unit A) c.hat d.hat).inv
        (vcomp (hcompSq (hcompSq c.η c.ε) (idSq d.hat)) (associator c.hat (unit B) d.hat).hom
          (Category.comp_id (𝟙 A)) (Category.comp_id (𝟙 C)))
        (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 C)) := by
    rw [DoubleCategory.associator_naturality c.η c.ε (idSq d.hat)]
    exact ((associator (unit A) c.hat d.hat).inv_vcomp_hom_vcomp _).symm
  have n1 := DoubleCategory.associator_naturality c.η (unitSq f) (hcompSq c.ε (idSq d.hat))
  refine (associator c.hat (unit B) (unit B ⊙ d.hat)).eq_gcomp_inv_of_gcomp_hom_eq ?_
  refine n1.trans ?_
  rw [e2, ← DoubleCategory.vcomp_id c.η, ← DoubleCategory.id_vcomp c.η]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (idSq (unit A)) c.η (Category.id_comp (𝟙 A))
    (Category.id_comp f)) (vcomp (leftUnitor (c.hat ⊙ d.hat)).hom
    (hcompSq c.ε (idSq d.hat)) (Category.id_comp f) (Category.id_comp (𝟙 C))) (idSq c.hat)
    (leftUnitor (unit B ⊙ d.hat)).inv (Category.comp_id (𝟙 A)) (Category.comp_id f)
    (Category.comp_id (𝟙 C))]
  rw [DoubleCategory.hcompSq_vcomp (idSq (unit A)) (leftUnitor (c.hat ⊙ d.hat)).hom c.η
    (hcompSq c.ε (idSq d.hat)) (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 C))]
  rw [e3, c.hcomp_eq]

/-- `R3 = (1_f̂ ⊙ₘ η_g) ⊙ₘ (U_g ⊙ₘ ε_g)` as a composite of structural cells (the node's step 5): the
naturality of `a` at `(1_f̂, η_g, U_g ⊙ₘ ε_g)` and at `(η_g, U_g, ε_g)`, the naturality of `r` at the square
`η_g`, the interchange law with identity squares, and (C2) for `ĝ`. -/
private theorem hcompSq_id_eta_unit_eps :
    hcompSq (hcompSq (idSq c.hat) d.η) (hcompSq (unitSq g) d.ε) =
      gcomp (gcomp (associator c.hat (unit B) (unit B ⊙ d.hat)).hom
        (hcompSq (idSq c.hat)
          (vcomp (associator (unit B) (unit B) d.hat).inv
            (vcomp (vcomp (vcomp (hcompSq (rightUnitor (unit B)).hom (idSq d.hat))
                (gcomp (leftUnitor d.hat).hom (rightUnitor d.hat).inv)
                (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 C)))
              (hcompSq (rightUnitor d.hat).inv (idSq (unit C)))
              (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 C)))
              (associator d.hat (unit C) (unit C)).hom (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 C)))
            (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 C)))))
        (associator c.hat d.hat (unit C ⊙ unit C)).inv := by
  have e4 : hcompSq d.η (unitSq g) =
      vcomp (vcomp (rightUnitor (unit B)).hom d.η (Category.id_comp (𝟙 B)) (Category.id_comp g))
        (rightUnitor d.hat).inv (Category.comp_id (𝟙 B)) (Category.comp_id g) := by
    rw [← DoubleCategory.rightUnitor_naturality d.η]
    exact ((rightUnitor d.hat).vcomp_hom_vcomp_inv _).symm
  have e5 : hcompSq d.η (hcompSq (unitSq g) d.ε) =
      vcomp (associator (unit B) (unit B) d.hat).inv
        (vcomp (hcompSq (hcompSq d.η (unitSq g)) d.ε) (associator d.hat (unit C) (unit C)).hom
          (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 C)))
        (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 C)) := by
    rw [DoubleCategory.associator_naturality d.η (unitSq g) d.ε]
    exact ((associator (unit B) (unit B) d.hat).inv_vcomp_hom_vcomp _).symm
  have n3 := DoubleCategory.associator_naturality (idSq c.hat) d.η (hcompSq (unitSq g) d.ε)
  refine (associator c.hat d.hat (unit C ⊙ unit C)).eq_gcomp_inv_of_gcomp_hom_eq ?_
  refine n3.trans ?_
  rw [e5, e4, ← DoubleCategory.vcomp_id d.ε, ← DoubleCategory.id_vcomp d.ε]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (rightUnitor (unit B)).hom d.η (Category.id_comp (𝟙 B))
    (Category.id_comp g)) (vcomp (idSq d.hat) d.ε (Category.id_comp g) (Category.id_comp (𝟙 C)))
    (rightUnitor d.hat).inv (idSq (unit C)) (Category.comp_id (𝟙 B)) (Category.comp_id g)
    (Category.comp_id (𝟙 C))]
  rw [DoubleCategory.hcompSq_vcomp (rightUnitor (unit B)).hom (idSq d.hat) d.η d.ε
    (Category.id_comp (𝟙 B)) (Category.id_comp g) (Category.id_comp (𝟙 C))]
  rw [d.hcomp_eq]

/-- (C2) for the composite structure (Shulman, Lemma 3.13; the node's steps 3-6):
`η ⊙ₘ ε = l_{f̂ ⊙ ĝ}` then `r_{f̂ ⊙ ĝ}⁻¹` as globular squares `U_A ⊙ (f̂ ⊙ ĝ) → (f̂ ⊙ ĝ) ⊙ U_C`.

**Proof** (formalized below: `hcompSq_compEta_compEps`, `hcompSq_eta_unit_eps_id`,
`hcompSq_id_eta_unit_eps` and the coherence lemma `comp_hcomp_coherence`). Pad `η` and `ε` to four rows with matching middle
boundaries `(𝟙 A, f, g, 𝟙 C)`: `η = l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1_f̂ ⊙ₘ η_g)` then `1_{f̂ ⊙ ĝ}`
and `ε = 1_{f̂ ⊙ ĝ}` then `(ε_f ⊙ₘ 1_ĝ)` then `(U_g ⊙ₘ ε_g)` then `l_{U_C}`; the interchange law
(`DoubleCategory.hcompSq_vcomp`, four rows) gives `η ⊙ₘ ε = R1` then `R2` then `R3` then `R4`, with
`R1 = l_{U_A}⁻¹ ⊙ₘ 1_{f̂ ⊙ ĝ}`, `R2 = (η_f ⊙ₘ U_f) ⊙ₘ (ε_f ⊙ₘ 1_ĝ)`, `R3 = (1_f̂ ⊙ₘ η_g) ⊙ₘ (U_g ⊙ₘ ε_g)`,
`R4 = 1_{f̂ ⊙ ĝ} ⊙ₘ l_{U_C}`, all globular. `R2`: by `associator_naturality` (at all squares),
`R2 = a` then `(η_f ⊙ₘ (U_f ⊙ₘ (ε_f ⊙ₘ 1_ĝ)))` then `a⁻¹` and `U_f ⊙ₘ (ε_f ⊙ₘ 1_ĝ) = a⁻¹` then
`((U_f ⊙ₘ ε_f) ⊙ₘ 1_ĝ)` then `a`; by `leftUnitor_naturality` at `ε_f`, `U_f ⊙ₘ ε_f = l_f̂` then `ε_f`
then `l_{U_B}⁻¹`; by the interchange law with identity squares and (C2) for `f̂`
(`η_f ⊙ₘ ε_f = l_f̂` then `r_f̂⁻¹`), `R2` is a composite of associators, unitors, their inverses and
whiskerings. `R3`: likewise with `rightUnitor_naturality` at `η_g` (`η_g ⊙ₘ U_g = r_{U_B}` then `η_g`
then `r_ĝ⁻¹`) and (C2) for `ĝ`. So `η ⊙ₘ ε` and `l_{f̂ ⊙ ĝ}` then `r_{f̂ ⊙ ĝ}⁻¹` are two 2-cells
`U_A ⊙ (f̂ ⊙ ĝ) → (f̂ ⊙ ĝ) ⊙ U_C` of the horizontal bicategory `H(D)`
(`Cattrace.DoubleCategory.Horizontal`, whose 2-cells are the globular squares and whose whiskerings
are `⊙ₘ` with identity squares) built from the structural isomorphisms alone; by the coherence
theorem for bicategories (Mathlib `CategoryTheory.FreeBicategory.locally_thin`, the tactic
`bicategory_coherence`) they are equal. -/
theorem comp_hcomp_eq :
    hcompSq (c.compEta d) (c.compEps d) =
      gcomp (leftUnitor (c.hat ⊙ d.hat)).hom (rightUnitor (c.hat ⊙ d.hat)).inv := by
  rw [c.hcompSq_compEta_compEps d, c.hcompSq_eta_unit_eps_id d, c.hcompSq_id_eta_unit_eps d]
  exact comp_hcomp_coherence (B := Horizontal D₀) (a := ⟨A⟩) (b := ⟨B⟩) (c := ⟨C⟩) c.hat d.hat

/-- **Shulman's Lemma 3.13** (`smbicat.tex` lines 830-860; node `shulman_symmetric_3_13`): the
horizontal composite `f̂ ⊙ ĝ : A ⇸ C` of companions `f̂` of `f : A ⟶ B` and `ĝ` of `g : B ⟶ C` is a
companion of `f ≫ g` (Shulman's `g f`), with the squares `ε = (ε_f ⊙ₘ 1_ĝ)` then `(U_g ⊙ₘ ε_g)` then
`l_{U_C}` (`compEps`) and `η = l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1_f̂ ⊙ₘ η_g)` (`compEta`); (C1) is
`comp_vcomp_eq`, (C2) is `comp_hcomp_eq`. This is "the composite companion structure" every later
node means. In `Mod(C)` it is the base-change bimodule `_A C_C ≅ _A B_B ⊗_B _B C_C` of a composite
monoid map (Shulman's Examples 3.6). -/
def comp : Companion (f ≫ g) where
  hat := c.hat ⊙ d.hat
  ε := c.compEps d
  η := c.compEta d
  vcomp_eq := c.comp_vcomp_eq d
  hcomp_eq := c.comp_hcomp_eq d

@[simp] theorem comp_hat : (c.comp d).hat = c.hat ⊙ d.hat := rfl
@[simp] theorem comp_ε : (c.comp d).ε = c.compEps d := rfl
@[simp] theorem comp_η : (c.comp d).η = c.compEta d := rfl

end Companion

/-! ### The dual for conjoints

Shulman, line 702: "We state most of them only for companions, but all have dual versions for
conjoints." A conjoint is a companion in `D^{h·op}` (Definition 3.1, lines 598-602), where the
horizontal composite is reversed, `hcompSq α β` reads `hcompSq β α`, and the unitors `l`, `r` exchange
roles; so the composite conjoint of `f ≫ g` is `ǧ ⊙ f̌ : C ⇸ A`, with the squares of `Companion.comp`
read backwards. The node `lem_theta_conjoint_cells` collects the conjoint duals; this one lives here
(the node's names table). -/

namespace Conjoint

variable {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C} (c : Conjoint f) (d : Conjoint g)

/-- The square `ε'` of the composite conjoint structure on `ǧ ⊙ f̌` (the first pasting of Lemma 3.13
read in `D^{h·op}`): `(1_ǧ ⊙ₘ ε'_f)` then `(ε'_g ⊙ₘ U_g)` then `r_{U_C}`, a square
`ǧ ⊙ f̌ → ǧ ⊙ U_B → U_C ⊙ U_C → U_C` over `(𝟙 C, f ≫ g)`. -/
def compEps : Sq (𝟙 C) (f ≫ g) (d.check ⊙ c.check) (unit C) :=
  vcomp (vcomp (hcompSq (idSq d.check) c.ε') (hcompSq d.ε' (unitSq g)) (Category.id_comp (𝟙 C)) rfl)
    (rightUnitor (unit C)).hom (Category.id_comp (𝟙 C)) (Category.comp_id (f ≫ g))

/-- The square `η'` of the composite conjoint structure on `ǧ ⊙ f̌` (the second pasting of Lemma 3.13
read in `D^{h·op}`): `r_{U_A}⁻¹` then `(U_f ⊙ₘ η'_f)` then `(η'_g ⊙ₘ 1_f̌)`, a square
`U_A → U_A ⊙ U_A → U_B ⊙ f̌ → ǧ ⊙ f̌` over `(f ≫ g, 𝟙 A)`. -/
def compEta : Sq (f ≫ g) (𝟙 A) (unit A) (d.check ⊙ c.check) :=
  vcomp (rightUnitor (unit A)).inv
    (vcomp (hcompSq (unitSq f) c.η') (hcompSq d.η' (idSq c.check)) rfl (Category.id_comp (𝟙 A)))
    (Category.id_comp (f ≫ g)) (Category.id_comp (𝟙 A))

/-- The four middle squares of `η'` then `ε'` (the dual of `Companion.compEta_compEps_middle`):
`(U_f ⊙ₘ η'_f)` then `(η'_g ⊙ₘ 1_f̌)` then `(1_ǧ ⊙ₘ ε'_f)` then `(ε'_g ⊙ₘ U_g)` is `U_{f ≫ g} ⊙ₘ U_{f ≫ g}`,
by the interchange law applied to the two columns (`U_f` then `η'_g` then `ε'_g` and `η'_f` then `ε'_f` then
`U_g`), (C1') for `f̌` and `ǧ` and the functoriality of `U`. -/
private theorem compEta_compEps_middle :
    vcomp (vcomp (hcompSq (unitSq f) c.η') (hcompSq d.η' (idSq c.check)) rfl (Category.id_comp (𝟙 A)))
        (vcomp (hcompSq (idSq d.check) c.ε') (hcompSq d.ε' (unitSq g)) (Category.id_comp (𝟙 C)) rfl)
        (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g)) =
      hcompSq (unitSq (f ≫ g)) (unitSq (f ≫ g)) := by
  -- the two rows of `η'`: `(U_f then η'_g) ⊙ₘ (η'_f then 1_f̌) = (U_f then η'_g) ⊙ₘ η'_f`
  rw [← DoubleCategory.hcompSq_vcomp (unitSq f) c.η' d.η' (idSq c.check) rfl (Category.comp_id f)
    (Category.id_comp (𝟙 A)), DoubleCategory.vcomp_id]
  -- the two rows of `ε'`: `(1_ǧ then ε'_g) ⊙ₘ (ε'_f then U_g) = ε'_g ⊙ₘ (ε'_f then U_g)`
  rw [← DoubleCategory.hcompSq_vcomp (idSq d.check) c.ε' d.ε' (unitSq g) (Category.id_comp (𝟙 C))
    (Category.id_comp g) rfl, DoubleCategory.id_vcomp]
  -- the two columns
  rw [← DoubleCategory.hcompSq_vcomp (vcomp (unitSq f) d.η' rfl (Category.comp_id f)) c.η' d.ε'
    (vcomp c.ε' (unitSq g) (Category.id_comp g) rfl) (Category.comp_id (f ≫ g)) rfl
    (Category.id_comp (f ≫ g))]
  -- left column: `(U_f then η'_g) then ε'_g = U_f then (η'_g then ε'_g) = U_f then U_g = U_{f ≫ g}`
  rw [DoubleCategory.vcomp_assoc (unitSq f) d.η' d.ε' rfl (Category.comp_id f) (Category.comp_id g)
    (Category.id_comp g) (Category.comp_id (f ≫ g)) rfl rfl rfl, d.vcomp_eq]
  -- right column: `η'_f then (ε'_f then U_g) = (η'_f then ε'_f) then U_g = U_f then U_g = U_{f ≫ g}`
  rw [← DoubleCategory.vcomp_assoc c.η' c.ε' (unitSq g) (Category.comp_id f) (Category.id_comp f)
    (Category.id_comp g) rfl rfl rfl rfl (Category.id_comp (f ≫ g)), c.vcomp_eq]
  rw [← DoubleCategory.unitSq_comp (rfl : f ≫ g = f ≫ g)]

/-- (C1') for the composite conjoint structure: `η'` then `ε'` is `U_{f ≫ g}`, over the boundary
`(f ≫ g, f ≫ g)` given by the unit laws of `D₀`. **Proof** (the dual of `Companion.comp_vcomp_eq`,
Lemma 3.13 read in `D^{h·op}`): reassociate to `r_{U_A}⁻¹` then `(middle` then `r_{U_C})`; by the
interchange law (`hcompSq_vcomp`) applied to the two columns, `U_f` then `η'_g` then `ε'_g` and
`η'_f` then `ε'_f` then `U_g`, with (C1') for `f̌` and `ǧ` and the functoriality of `U` (`unitSq_comp`),
the middle is `U_{f ≫ g} ⊙ₘ U_{f ≫ g}`; then `(U_{f ≫ g} ⊙ₘ U_{f ≫ g})` then `r_{U_C}` `= r_{U_A}` then
`U_{f ≫ g}` by `rightUnitor_naturality` at the square `U_{f ≫ g}`, and `r_{U_A}⁻¹` then `r_{U_A}`
cancels. -/
theorem comp_vcomp_eq :
    vcomp (c.compEta d) (c.compEps d) (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g)) =
      unitSq (f ≫ g) := by
  unfold compEta compEps
  -- `r⁻¹ then (middle₁ then (middle₂ then r))`
  rw [DoubleCategory.vcomp_assoc (rightUnitor (unit A)).inv _ _ (Category.id_comp (f ≫ g))
    (Category.id_comp (𝟙 A)) (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g))
    (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g)) (Category.id_comp (f ≫ g))
    (Category.id_comp (f ≫ g))]
  -- `r⁻¹ then ((middle₁ then middle₂) then r)`
  rw [← DoubleCategory.vcomp_assoc _ _ (rightUnitor (unit C)).hom (Category.comp_id (f ≫ g))
    (Category.id_comp (f ≫ g)) (Category.id_comp (𝟙 C)) (Category.comp_id (f ≫ g))
    (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g))
    (Category.id_comp (f ≫ g))]
  rw [c.compEta_compEps_middle d, DoubleCategory.rightUnitor_naturality (unitSq (f ≫ g))]
  exact (rightUnitor (unit A)).inv_vcomp_hom_vcomp (unitSq (f ≫ g))

/-- The padded interchange for conjoints (the mirror of `Companion.hcompSq_compEta_compEps`):
`ε' ⊙ₘ η' = R1'` then `R2'` then `R3'` then `R4'`, after padding `ε'` and `η'` to four rows with the middle
boundaries `(𝟙 A, f, g, 𝟙 C)` by identity squares. -/
private theorem hcompSq_compEps_compEta :
    hcompSq (c.compEps d) (c.compEta d) =
      vcomp (vcomp (vcomp (hcompSq (idSq (d.check ⊙ c.check)) (rightUnitor (unit A)).inv)
            (hcompSq (hcompSq (idSq d.check) c.ε') (hcompSq (unitSq f) c.η'))
            (Category.id_comp (𝟙 C)) (Category.id_comp (𝟙 A)))
          (hcompSq (hcompSq d.ε' (unitSq g)) (hcompSq d.η' (idSq c.check)))
          (Category.id_comp (𝟙 C)) (Category.id_comp (𝟙 A)))
        (hcompSq (rightUnitor (unit C)).hom (idSq (d.check ⊙ c.check)))
        (Category.id_comp (𝟙 C)) (Category.comp_id (𝟙 A)) := by
  unfold compEta compEps
  rw [← DoubleCategory.vcomp_assoc (rightUnitor (unit A)).inv (hcompSq (unitSq f) c.η')
    (hcompSq d.η' (idSq c.check)) (Category.id_comp f) (Category.id_comp (𝟙 A)) rfl
    (Category.id_comp (𝟙 A)) rfl (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g))
    (Category.id_comp (𝟙 A))]
  rw [← DoubleCategory.vcomp_id (vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c.η')
    (Category.id_comp f) (Category.id_comp (𝟙 A))) (hcompSq d.η' (idSq c.check)) rfl
    (Category.id_comp (𝟙 A)))]
  conv_lhs => rw [← DoubleCategory.id_vcomp (hcompSq (idSq d.check) c.ε')]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (vcomp (idSq (d.check ⊙ c.check)) (hcompSq (idSq d.check) c.ε')
    (Category.id_comp (𝟙 C)) (Category.id_comp f)) (hcompSq d.ε' (unitSq g)) (Category.id_comp (𝟙 C)) rfl)
    (vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c.η') (Category.id_comp f)
      (Category.id_comp (𝟙 A))) (hcompSq d.η' (idSq c.check)) rfl (Category.id_comp (𝟙 A)))
    (rightUnitor (unit C)).hom (idSq (d.check ⊙ c.check)) (Category.id_comp (𝟙 C))
    (Category.comp_id (f ≫ g)) (Category.comp_id (𝟙 A))]
  rw [DoubleCategory.hcompSq_vcomp (vcomp (idSq (d.check ⊙ c.check)) (hcompSq (idSq d.check) c.ε')
    (Category.id_comp (𝟙 C)) (Category.id_comp f))
    (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c.η') (Category.id_comp f)
      (Category.id_comp (𝟙 A))) (hcompSq d.ε' (unitSq g)) (hcompSq d.η' (idSq c.check))
    (Category.id_comp (𝟙 C)) rfl (Category.id_comp (𝟙 A))]
  rw [DoubleCategory.hcompSq_vcomp (idSq (d.check ⊙ c.check)) (rightUnitor (unit A)).inv
    (hcompSq (idSq d.check) c.ε') (hcompSq (unitSq f) c.η') (Category.id_comp (𝟙 C))
    (Category.id_comp f) (Category.id_comp (𝟙 A))]

/-- `R2' = (1_ǧ ⊙ₘ ε'_f) ⊙ₘ (U_f ⊙ₘ η'_f)` as a composite of structural cells (the mirror of
`Companion.hcompSq_id_eta_unit_eps`): the naturality of `a` at `(1_ǧ, ε'_f, U_f ⊙ₘ η'_f)` and at
`(ε'_f, U_f, η'_f)`, the naturality of `r` at the square `ε'_f`, the interchange law with identity squares,
and (C2') for `f̌`. -/
private theorem hcompSq_id_eps_unit_eta :
    hcompSq (hcompSq (idSq d.check) c.ε') (hcompSq (unitSq f) c.η') =
      gcomp (gcomp (associator d.check c.check (unit A ⊙ unit A)).hom
        (hcompSq (idSq d.check)
          (vcomp (associator c.check (unit A) (unit A)).inv
            (vcomp (vcomp (vcomp (hcompSq (rightUnitor c.check).hom (idSq (unit A)))
                (gcomp (rightUnitor c.check).hom (leftUnitor c.check).inv)
                (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)))
              (hcompSq (rightUnitor (unit B)).inv (idSq c.check))
              (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 A)))
              (associator (unit B) (unit B) c.check).hom (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 A)))
            (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)))))
        (associator d.check (unit B) (unit B ⊙ c.check)).inv := by
  have e4 : hcompSq c.ε' (unitSq f) =
      vcomp (vcomp (rightUnitor c.check).hom c.ε' (Category.id_comp (𝟙 B)) (Category.id_comp f))
        (rightUnitor (unit B)).inv (Category.comp_id (𝟙 B)) (Category.comp_id f) := by
    rw [← DoubleCategory.rightUnitor_naturality c.ε']
    exact ((rightUnitor (unit B)).vcomp_hom_vcomp_inv _).symm
  have e5 : hcompSq c.ε' (hcompSq (unitSq f) c.η') =
      vcomp (associator c.check (unit A) (unit A)).inv
        (vcomp (hcompSq (hcompSq c.ε' (unitSq f)) c.η') (associator (unit B) (unit B) c.check).hom
          (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 A)))
        (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) := by
    rw [DoubleCategory.associator_naturality c.ε' (unitSq f) c.η']
    exact ((associator c.check (unit A) (unit A)).inv_vcomp_hom_vcomp _).symm
  have n3 := DoubleCategory.associator_naturality (idSq d.check) c.ε' (hcompSq (unitSq f) c.η')
  refine (associator d.check (unit B) (unit B ⊙ c.check)).eq_gcomp_inv_of_gcomp_hom_eq ?_
  refine n3.trans ?_
  rw [e5, e4, ← DoubleCategory.vcomp_id c.η', ← DoubleCategory.id_vcomp c.η']
  rw [DoubleCategory.hcompSq_vcomp (vcomp (rightUnitor c.check).hom c.ε' (Category.id_comp (𝟙 B))
    (Category.id_comp f)) (vcomp (idSq (unit A)) c.η' (Category.id_comp f) (Category.id_comp (𝟙 A)))
    (rightUnitor (unit B)).inv (idSq c.check) (Category.comp_id (𝟙 B)) (Category.comp_id f)
    (Category.comp_id (𝟙 A))]
  rw [DoubleCategory.hcompSq_vcomp (rightUnitor c.check).hom (idSq (unit A)) c.ε' c.η'
    (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 A))]
  rw [c.hcomp_eq]

/-- `R3' = (ε'_g ⊙ₘ U_g) ⊙ₘ (η'_g ⊙ₘ 1_f̌)` as a composite of structural cells (the mirror of
`Companion.hcompSq_eta_unit_eps_id`): the naturality of `a` at `(ε'_g, U_g, η'_g ⊙ₘ 1_f̌)` and at
`(ε'_g, η'_g, 1_f̌)`, the naturality of `l` at the square `η'_g ⊙ₘ 1_f̌`, the interchange law with identity
squares, and (C2') for `ǧ`. -/
private theorem hcompSq_eps_unit_eta_id :
    hcompSq (hcompSq d.ε' (unitSq g)) (hcompSq d.η' (idSq c.check)) =
      gcomp (gcomp (associator d.check (unit B) (unit B ⊙ c.check)).hom
        (vcomp (vcomp (hcompSq (idSq d.check) (leftUnitor (unit B ⊙ c.check)).hom)
          (vcomp (associator d.check (unit B) c.check).inv
            (vcomp (hcompSq (gcomp (rightUnitor d.check).hom (leftUnitor d.check).inv) (idSq c.check))
              (associator (unit C) d.check c.check).hom (Category.comp_id (𝟙 C)) (Category.comp_id (𝟙 A)))
            (Category.id_comp (𝟙 C)) (Category.id_comp (𝟙 A)))
          (Category.id_comp (𝟙 C)) (Category.id_comp (𝟙 A)))
          (hcompSq (idSq (unit C)) (leftUnitor (d.check ⊙ c.check)).inv)
          (Category.comp_id (𝟙 C)) (Category.comp_id (𝟙 A))))
        (associator (unit C) (unit C) (d.check ⊙ c.check)).inv := by
  have e2 : hcompSq (unitSq g) (hcompSq d.η' (idSq c.check)) =
      vcomp (vcomp (leftUnitor (unit B ⊙ c.check)).hom (hcompSq d.η' (idSq c.check))
          (Category.id_comp g) (Category.id_comp (𝟙 A)))
        (leftUnitor (d.check ⊙ c.check)).inv (Category.comp_id g) (Category.comp_id (𝟙 A)) := by
    rw [← DoubleCategory.leftUnitor_naturality (hcompSq d.η' (idSq c.check))]
    exact ((leftUnitor (d.check ⊙ c.check)).vcomp_hom_vcomp_inv _).symm
  have e3 : hcompSq d.ε' (hcompSq d.η' (idSq c.check)) =
      vcomp (associator d.check (unit B) c.check).inv
        (vcomp (hcompSq (hcompSq d.ε' d.η') (idSq c.check)) (associator (unit C) d.check c.check).hom
          (Category.comp_id (𝟙 C)) (Category.comp_id (𝟙 A)))
        (Category.id_comp (𝟙 C)) (Category.id_comp (𝟙 A)) := by
    rw [DoubleCategory.associator_naturality d.ε' d.η' (idSq c.check)]
    exact ((associator d.check (unit B) c.check).inv_vcomp_hom_vcomp _).symm
  have n1 := DoubleCategory.associator_naturality d.ε' (unitSq g) (hcompSq d.η' (idSq c.check))
  refine (associator (unit C) (unit C) (d.check ⊙ c.check)).eq_gcomp_inv_of_gcomp_hom_eq ?_
  refine n1.trans ?_
  rw [e2, ← DoubleCategory.vcomp_id d.ε', ← DoubleCategory.id_vcomp d.ε']
  rw [DoubleCategory.hcompSq_vcomp (vcomp (idSq d.check) d.ε' (Category.id_comp (𝟙 C))
    (Category.id_comp g)) (vcomp (leftUnitor (unit B ⊙ c.check)).hom
    (hcompSq d.η' (idSq c.check)) (Category.id_comp g) (Category.id_comp (𝟙 A))) (idSq (unit C))
    (leftUnitor (d.check ⊙ c.check)).inv (Category.comp_id (𝟙 C)) (Category.comp_id g)
    (Category.comp_id (𝟙 A))]
  rw [DoubleCategory.hcompSq_vcomp (idSq d.check) (leftUnitor (unit B ⊙ c.check)).hom d.ε'
    (hcompSq d.η' (idSq c.check)) (Category.id_comp (𝟙 C)) (Category.id_comp g) (Category.id_comp (𝟙 A))]
  rw [e3, d.hcomp_eq]

/-- (C2') for the composite conjoint structure: `ε' ⊙ₘ η' = r_{ǧ ⊙ f̌}` then `l_{ǧ ⊙ f̌}⁻¹` as globular
squares `(ǧ ⊙ f̌) ⊙ U_A → U_C ⊙ (ǧ ⊙ f̌)`. **Proof** (formalized below, the mirror of `Companion.comp_hcomp_eq`: `hcompSq_compEps_compEta`,
`hcompSq_id_eps_unit_eta`, `hcompSq_eps_unit_eta_id`, `comp_hcomp_coherence'`), Lemma 3.13 read in `D^{h·op}`: pad `ε'` and `η'` to four rows with matching middle
boundaries, apply the interchange law, reduce the two middle rows by the naturality of `a`, `l`, `r`
at the squares `ε'_f`, `η'_g` and by (C2') for `f̌` and `ǧ`, and conclude by the coherence theorem for
bicategories in `H(D)`. -/
theorem comp_hcomp_eq :
    hcompSq (c.compEps d) (c.compEta d) =
      gcomp (rightUnitor (d.check ⊙ c.check)).hom (leftUnitor (d.check ⊙ c.check)).inv := by
  rw [c.hcompSq_compEps_compEta d, c.hcompSq_id_eps_unit_eta d, c.hcompSq_eps_unit_eta_id d]
  exact comp_hcomp_coherence' (B := Horizontal D₀) (a := ⟨A⟩) (b := ⟨B⟩) (c := ⟨C⟩) d.check c.check

/-- **Shulman's Lemma 3.13 for conjoints** (the lemma read in `D^{h·op}`, line 702): the horizontal
composite `ǧ ⊙ f̌ : C ⇸ A` of conjoints `f̌` of `f : A ⟶ B` and `ǧ` of `g : B ⟶ C` is a conjoint of
`f ≫ g`, with the squares `compEps` and `compEta`; (C1') is `comp_vcomp_eq`, (C2') is `comp_hcomp_eq`.
In `Mod(C)` it is the base-change bimodule `_C C_A ≅ _C C_B ⊗_B _B B_A` of a composite monoid map. -/
def comp : Conjoint (f ≫ g) where
  check := d.check ⊙ c.check
  ε' := c.compEps d
  η' := c.compEta d
  vcomp_eq := c.comp_vcomp_eq d
  hcomp_eq := c.comp_hcomp_eq d

@[simp] theorem comp_check : (c.comp d).check = d.check ⊙ c.check := rfl
@[simp] theorem comp_ε' : (c.comp d).ε' = c.compEps d := rfl
@[simp] theorem comp_η' : (c.comp d).η' = c.compEta d := rfl

end Conjoint

end Cattrace.DoubleCategory
