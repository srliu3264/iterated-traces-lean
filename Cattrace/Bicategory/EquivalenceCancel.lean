import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cancelling an equivalence 1-cell on either side of a 2-cell

Let `e : X ⟶ Y` be an equivalence 1-cell of a bicategory `B`, with chosen inverse `e' : Y ⟶ X`
and chosen invertible 2-cells `η : 𝟙 X ≅ e ≫ e'` and `ε : e' ≫ e ≅ 𝟙 Y`. A 2-cell
`θ : e ≫ g ⟶ e ≫ h` between composites that begin with `e` can be *cancelled along `e`* to a
2-cell `g ⟶ h`, and likewise a 2-cell `g ≫ e ⟶ h ≫ e` between composites that end with `e`; when
`θ` is invertible so is its cancellation, with the inverse given by the same formula applied to
`θ⁻¹`. This is the standard fact that whiskering with an equivalence is fully faithful on
hom-categories, in the form the DAG needs: a chosen invertible 2-cell between the cancelled
1-cells, not merely its existence.

DAG node `lem_whisker_cancel_equivalence` (created by the splitter of
`lem_unit_equivalences_agree`, which uses the right cancellation along `L_I` and the left
cancellation along `R_{I ⊗ I}` of a monoidal bicategory). Source: not stated as such in the
literature; the data are those of an adjoint equivalence, Johnson–Yau, *2-Dimensional Categories*,
Definition `definition:internal-equivalence`
(`literature/johnson-yau-2-dimensional-categories/src/adjunctions.tex` lines 1019-1028); Johnson–Yau
use the consequence in Example `example:equiv-in-bicatpsAB` (lines 1133-1145, "composition with
`φ^•_X` and `φ_Y` induces an equivalence of categories") and Proposition `proposition:equiv-via-isos`
(line 1063) without writing the cancellation. The Mathlib analogue for an adjunction is the pair
of hom-set bijections `CategoryTheory.Bicategory.Adjunction.homEquiv₁`, `homEquiv₂`
(`Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean`). The 1-categorical analogue: an
isomorphism cancels on either side of an equation.

## Which data

The triangle identities are not used, so only the invertible 2-cell that each cancellation
involves is assumed: the left cancellation needs `ε : e' ≫ e ≅ 𝟙 Y` alone, the right cancellation
`η : 𝟙 X ≅ e ≫ e'` alone. In the project these come from Mathlib's
`CategoryTheory.Bicategory.Equivalence X Y` (notation `X ≌ Y`, an adjoint equivalence; DAG node
`mathlib_bicategory_equivalence`): for `e : X ≌ Y` the data are `e.hom`, `e.inv`, `e.unit` and
`e.counit`, and `Bicategory.Equivalence.leftCancel`, `rightCancel` below apply the two
cancellations to them. The identities `e ◁ (leftCancel ε θ) = θ` and `(rightCancel η θ) ▷ e = θ`,
which do need the triangle identities, are not claimed here (nor by the node).

## Main declarations

Conventions: composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the paper's `f ⊙ g`); `◁`, `▷`
are the whiskerings, `α_`, `λ_`, `ρ_` the associator and unitors.

* `CategoryTheory.Bicategory.leftCancel ε θ : g ⟶ h` for `θ : e ≫ g ⟶ e ≫ h` (the node's `e \ θ`):
  `(λ_ g).inv ≫ ε.inv ▷ g ≫ (α_ e' e g).hom ≫ e' ◁ θ ≫ (α_ e' e h).inv ≫ ε.hom ▷ h ≫ (λ_ h).hom`.
* `CategoryTheory.Bicategory.rightCancel η θ : g ⟶ h` for `θ : g ≫ e ⟶ h ≫ e` (the node's `θ / e`):
  `(ρ_ g).inv ≫ g ◁ η.hom ≫ (α_ g e e').inv ≫ θ ▷ e' ≫ (α_ h e e').hom ≫ h ◁ η.inv ≫ (ρ_ h).hom`.
* `leftCancel_id`, `leftCancel_comp`, `rightCancel_id`, `rightCancel_comp`: the cancellations are
  functorial in `θ` (they preserve identities and vertical composition).
* `leftCancelIso ε θ : g ≅ h` for `θ : e ≫ g ≅ e ≫ h`, with `hom = leftCancel ε θ.hom` and
  `inv = leftCancel ε θ.inv`, and `rightCancelIso`: claims (a) and (b) of the node; the instances
  `IsIso (leftCancel ε θ)`, `IsIso (rightCancel η θ)` for invertible `θ`, and `inv_leftCancel`,
  `inv_rightCancel`: the inverse is the cancellation of the inverse.
* `Bicategory.Equivalence.leftCancel e θ`, `rightCancel e θ`, `leftCancelIso`, `rightCancelIso`
  for `e : X ≌ Y`: the same with `ε := e.counit`, `η := e.unit`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {X Y W : B}

section LeftCancel

variable {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {g h k : Y ⟶ W}

/-- Left cancellation of `θ : e ≫ g ⟶ e ≫ h` along the equivalence 1-cell `e : X ⟶ Y` with
inverse `e' : Y ⟶ X` and invertible 2-cell `ε : e' ≫ e ≅ 𝟙 Y` (the node's `e \ θ`; DAG node
`lem_whisker_cancel_equivalence` (a), step 1): the composite of seven 2-cells of the hom-category
`B(Y, W)`,

`g --(λ_ g).inv--> 𝟙 Y ≫ g --ε.inv ▷ g--> (e' ≫ e) ≫ g --(α_ e' e g).hom--> e' ≫ (e ≫ g)
--e' ◁ θ--> e' ≫ (e ≫ h) --(α_ e' e h).inv--> (e' ≫ e) ≫ h --ε.hom ▷ h--> 𝟙 Y ≫ h --(λ_ h).hom--> h`,

each factor's target being the next one's source. For `e : X ≌ Y` (`mathlib_bicategory_equivalence`)
take `ε := e.counit`, see `Bicategory.Equivalence.leftCancel`. -/
def leftCancel (θ : e ≫ g ⟶ e ≫ h) : g ⟶ h :=
  (λ_ g).inv ≫ ε.inv ▷ g ≫ (α_ e' e g).hom ≫ e' ◁ θ ≫ (α_ e' e h).inv ≫ ε.hom ▷ h ≫ (λ_ h).hom

/-- Left cancellation of the identity 2-cell is the identity: in `leftCancel ε (𝟙 (e ≫ g))` the
middle factor `e' ◁ 𝟙 (e ≫ g)` is the identity (`whiskerLeft_id`), after which the associator,
`ε.inv ▷ g ≫ ε.hom ▷ g` and the unitor each cancel against their inverses (DAG node
`lem_whisker_cancel_equivalence`, step 2: the structure 2-cells and the whiskered `ε` are
isomorphisms). -/
@[simp]
theorem leftCancel_id : leftCancel ε (𝟙 (e ≫ g)) = 𝟙 g := by
  simp only [leftCancel, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc, Iso.inv_hom_id]

/-- Left cancellation preserves vertical composition: `leftCancel ε (θ ≫ θ') = leftCancel ε θ ≫
leftCancel ε θ'`. Whiskering by `e'` is a functor on hom-categories (`whiskerLeft_comp`,
`mathlib_whiskering_functor`), and between the two factors `e' ◁ θ`, `e' ◁ θ'` the composite
`(α_ e' e h).inv ≫ ε.hom ▷ h ≫ (λ_ h).hom ≫ (λ_ h).inv ≫ ε.inv ▷ h ≫ (α_ e' e h).hom` is the
identity (DAG node `lem_whisker_cancel_equivalence`, step 2). -/
@[reassoc]
theorem leftCancel_comp (θ : e ≫ g ⟶ e ≫ h) (θ' : e ≫ h ⟶ e ≫ k) :
    leftCancel ε (θ ≫ θ') = leftCancel ε θ ≫ leftCancel ε θ' := by
  simp only [leftCancel, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Claim (a) of DAG node `lem_whisker_cancel_equivalence`: the left cancellation of an invertible
2-cell `θ : e ≫ g ≅ e ≫ h` along `e` is an invertible 2-cell `g ≅ h`, with inverse the left
cancellation of `θ⁻¹`:
`(leftCancel ε θ.hom)⁻¹ = leftCancel ε θ.inv = (λ_ h).inv ≫ ε.inv ▷ h ≫ (α_ e' e h).hom ≫ e' ◁ θ.inv ≫
(α_ e' e g).inv ≫ ε.hom ▷ g ≫ (λ_ g).hom`.

**Proof** (step 2 of the node). Every factor of `leftCancel ε θ.hom` is invertible, and whiskering
carries inverses to inverses, so the inverse of the composite is the reversed composite of the
inverses, which is the formula applied to `θ.inv`; in Lean this is the functoriality of
`leftCancel`: `leftCancel ε θ.hom ≫ leftCancel ε θ.inv = leftCancel ε (θ.hom ≫ θ.inv) =
leftCancel ε (𝟙 _) = 𝟙 g` (`leftCancel_comp`, `Iso.hom_inv_id`, `leftCancel_id`), and symmetrically. ∎ -/
@[simps]
def leftCancelIso (θ : e ≫ g ≅ e ≫ h) : g ≅ h where
  hom := leftCancel ε θ.hom
  inv := leftCancel ε θ.inv
  hom_inv_id := by rw [← leftCancel_comp, Iso.hom_inv_id, leftCancel_id]
  inv_hom_id := by rw [← leftCancel_comp, Iso.inv_hom_id, leftCancel_id]

/-- The left cancellation of an invertible 2-cell is invertible (claim (a) of DAG node
`lem_whisker_cancel_equivalence`, as an `IsIso` instance; its inverse is `leftCancel ε (inv θ)`,
`inv_leftCancel`). -/
instance leftCancel_isIso (θ : e ≫ g ⟶ e ≫ h) [IsIso θ] : IsIso (leftCancel ε θ) :=
  ⟨⟨leftCancel ε (inv θ), by rw [← leftCancel_comp, IsIso.hom_inv_id, leftCancel_id],
    by rw [← leftCancel_comp, IsIso.inv_hom_id, leftCancel_id]⟩⟩

/-- The inverse of the left cancellation of an invertible `θ` is the left cancellation of `θ⁻¹`
(claim (a) of DAG node `lem_whisker_cancel_equivalence`). -/
@[simp]
theorem inv_leftCancel (θ : e ≫ g ⟶ e ≫ h) [IsIso θ] :
    inv (leftCancel ε θ) = leftCancel ε (inv θ) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [← leftCancel_comp, IsIso.hom_inv_id, leftCancel_id]

end LeftCancel

section RightCancel

variable {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {g h k : W ⟶ X}

/-- Right cancellation of `θ : g ≫ e ⟶ h ≫ e` along the equivalence 1-cell `e : X ⟶ Y` with
inverse `e' : Y ⟶ X` and invertible 2-cell `η : 𝟙 X ≅ e ≫ e'` (the node's `θ / e`; DAG node
`lem_whisker_cancel_equivalence` (b), step 3): the composite of seven 2-cells of the hom-category
`B(W, X)`,

`g --(ρ_ g).inv--> g ≫ 𝟙 X --g ◁ η.hom--> g ≫ (e ≫ e') --(α_ g e e').inv--> (g ≫ e) ≫ e'
--θ ▷ e'--> (h ≫ e) ≫ e' --(α_ h e e').hom--> h ≫ (e ≫ e') --h ◁ η.inv--> h ≫ 𝟙 X --(ρ_ h).hom--> h`.

For `e : X ≌ Y` (`mathlib_bicategory_equivalence`) take `η := e.unit`, see
`Bicategory.Equivalence.rightCancel`. -/
def rightCancel (θ : g ≫ e ⟶ h ≫ e) : g ⟶ h :=
  (ρ_ g).inv ≫ g ◁ η.hom ≫ (α_ g e e').inv ≫ θ ▷ e' ≫ (α_ h e e').hom ≫ h ◁ η.inv ≫ (ρ_ h).hom

/-- Right cancellation of the identity 2-cell is the identity (DAG node
`lem_whisker_cancel_equivalence`, step 4; `id_whiskerRight`, then the associator, `g ◁ η.hom ≫
g ◁ η.inv` and the unitor cancel). -/
@[simp]
theorem rightCancel_id : rightCancel η (𝟙 (g ≫ e)) = 𝟙 g := by
  simp only [rightCancel, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]

/-- Right cancellation preserves vertical composition: `rightCancel η (θ ≫ θ') = rightCancel η θ ≫
rightCancel η θ'` (`comp_whiskerRight`, `mathlib_whiskering_functor`; between `θ ▷ e'` and
`θ' ▷ e'` the composite `(α_ h e e').hom ≫ h ◁ η.inv ≫ (ρ_ h).hom ≫ (ρ_ h).inv ≫ h ◁ η.hom ≫
(α_ h e e').inv` is the identity; DAG node `lem_whisker_cancel_equivalence`, step 4). -/
@[reassoc]
theorem rightCancel_comp (θ : g ≫ e ⟶ h ≫ e) (θ' : h ≫ e ⟶ k ≫ e) :
    rightCancel η (θ ≫ θ') = rightCancel η θ ≫ rightCancel η θ' := by
  simp only [rightCancel, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_inv_hom_assoc]

/-- Claim (b) of DAG node `lem_whisker_cancel_equivalence`: the right cancellation of an invertible
2-cell `θ : g ≫ e ≅ h ≫ e` along `e` is an invertible 2-cell `g ≅ h`, with inverse the right
cancellation of `θ⁻¹`:
`(rightCancel η θ.hom)⁻¹ = rightCancel η θ.inv = (ρ_ h).inv ≫ h ◁ η.hom ≫ (α_ h e e').inv ≫
θ.inv ▷ e' ≫ (α_ g e e').hom ≫ g ◁ η.inv ≫ (ρ_ g).hom`.

**Proof** (step 4 of the node): as for `leftCancelIso`, with `η`, `η⁻¹` in place of `ε⁻¹`, `ε` and
the right whiskering `θ ▷ e'` in place of `e' ◁ θ`; in Lean by `rightCancel_comp`, `Iso.hom_inv_id`
and `rightCancel_id`. ∎ -/
@[simps]
def rightCancelIso (θ : g ≫ e ≅ h ≫ e) : g ≅ h where
  hom := rightCancel η θ.hom
  inv := rightCancel η θ.inv
  hom_inv_id := by rw [← rightCancel_comp, Iso.hom_inv_id, rightCancel_id]
  inv_hom_id := by rw [← rightCancel_comp, Iso.inv_hom_id, rightCancel_id]

/-- The right cancellation of an invertible 2-cell is invertible (claim (b) of DAG node
`lem_whisker_cancel_equivalence`, as an `IsIso` instance; its inverse is `rightCancel η (inv θ)`,
`inv_rightCancel`). -/
instance rightCancel_isIso (θ : g ≫ e ⟶ h ≫ e) [IsIso θ] : IsIso (rightCancel η θ) :=
  ⟨⟨rightCancel η (inv θ), by rw [← rightCancel_comp, IsIso.hom_inv_id, rightCancel_id],
    by rw [← rightCancel_comp, IsIso.inv_hom_id, rightCancel_id]⟩⟩

/-- The inverse of the right cancellation of an invertible `θ` is the right cancellation of `θ⁻¹`
(claim (b) of DAG node `lem_whisker_cancel_equivalence`). -/
@[simp]
theorem inv_rightCancel (θ : g ≫ e ⟶ h ≫ e) [IsIso θ] :
    inv (rightCancel η θ) = rightCancel η (inv θ) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [← rightCancel_comp, IsIso.hom_inv_id, rightCancel_id]

end RightCancel

namespace Equivalence

variable (e : X ≌ Y)

/-- Left cancellation along the adjoint equivalence `e : X ≌ Y` (Mathlib's
`Bicategory.Equivalence`, DAG node `mathlib_bicategory_equivalence`): `Bicategory.leftCancel` with
`ε := e.counit : e.inv ≫ e.hom ≅ 𝟙 Y`; the node's `e \ θ` for `θ : e ⊙ g ⇒ e ⊙ h`. -/
abbrev leftCancel {g h : Y ⟶ W} (θ : e.hom ≫ g ⟶ e.hom ≫ h) : g ⟶ h :=
  Bicategory.leftCancel e.counit θ

/-- Claim (a) of DAG node `lem_whisker_cancel_equivalence` for the adjoint equivalence `e : X ≌ Y`:
the invertible 2-cell `g ≅ h` cancelled from `θ : e.hom ≫ g ≅ e.hom ≫ h`, `Bicategory.leftCancelIso`
with `ε := e.counit`. -/
abbrev leftCancelIso {g h : Y ⟶ W} (θ : e.hom ≫ g ≅ e.hom ≫ h) : g ≅ h :=
  Bicategory.leftCancelIso e.counit θ

/-- Right cancellation along the adjoint equivalence `e : X ≌ Y`: `Bicategory.rightCancel` with
`η := e.unit : 𝟙 X ≅ e.hom ≫ e.inv`; the node's `θ / e` for `θ : g ⊙ e ⇒ h ⊙ e`. -/
abbrev rightCancel {g h : W ⟶ X} (θ : g ≫ e.hom ⟶ h ≫ e.hom) : g ⟶ h :=
  Bicategory.rightCancel e.unit θ

/-- Claim (b) of DAG node `lem_whisker_cancel_equivalence` for the adjoint equivalence `e : X ≌ Y`:
the invertible 2-cell `g ≅ h` cancelled from `θ : g ≫ e.hom ≅ h ≫ e.hom`,
`Bicategory.rightCancelIso` with `η := e.unit`. -/
abbrev rightCancelIso {g h : W ⟶ X} (θ : g ≫ e.hom ≅ h ≫ e.hom) : g ≅ h :=
  Bicategory.rightCancelIso e.unit θ

end Equivalence

end CategoryTheory.Bicategory
