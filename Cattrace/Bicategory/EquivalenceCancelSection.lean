import Cattrace.Bicategory.EquivalenceCancel

/-!
# The cancellations along an adjoint equivalence are inverse to whiskering

DAG node `lem_whisker_cancel_equivalence_section`. Let `e : X ⟶ Y` be an adjoint equivalence 1-cell
of a bicategory `B`, with adjoint inverse `e' : Y ⟶ X`, unit `η : 𝟙 X ≅ e ≫ e'` and counit
`ε : e' ≫ e ≅ 𝟙 Y` satisfying the triangle identities (Mathlib's `Bicategory.Equivalence`, DAG node
`mathlib_bicategory_equivalence`; `X ≌ Y`), and let `rightCancel η θ : g ⟶ h` (the node's `θ / e`,
for `θ : g ≫ e ⟶ h ≫ e`) and `leftCancel ε θ : g ⟶ h` (`e \ θ`, for `θ : e ≫ g ⟶ e ≫ h`) be the
cancellations of `Cattrace.Bicategory.EquivalenceCancel` (DAG node
`lem_whisker_cancel_equivalence`). This module proves the identities that module explicitly leaves
out, which need a triangle identity:

* (a) `rightCancel η θ ▷ e = θ` (`whiskerRight_rightCancel`);
* (b) `e ◁ leftCancel ε θ = θ` (`whiskerLeft_leftCancel`);

and their converses, which need only that `η`, resp. `ε`, is invertible:

* (c) `rightCancel η (α ▷ e) = α` (`rightCancel_whiskerRight`);
* (d) `leftCancel ε (e ◁ α) = α` (`leftCancel_whiskerLeft`).

So whiskering with `e` is fully faithful on hom-categories, with the cancellations as inverses:
`(g ⟶ h) ≃ (g ≫ e ⟶ h ≫ e)` (`whiskerRightHomEquiv`) and `(g ⟶ h) ≃ (e ≫ g ⟶ e ≫ h)`
(`whiskerLeftHomEquiv`), node step 12.

Source: not stated as such in Johnson–Yau, *2-Dimensional Categories* (the data are those of
Definition `definition:internal-equivalence`,
`literature/johnson-yau-2-dimensional-categories/src/adjunctions.tex` lines 1019-1028; the fact is
used in Example `example:equiv-in-bicatpsAB`, lines 1133-1145, and Proposition
`proposition:equiv-via-isos`, line 1063, without the identities). Mathlib pattern: the hom-set
bijections `Bicategory.Adjunction.homEquiv₁`, `homEquiv₂` of an adjunction
(`Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean`), whose inverse laws are the triangle
identities; the cancellations differ from them by the unit-isomorphism factors `N_h`, `M_g` (node
steps 4, 8), so the proofs below redo the computation of `homEquiv₂.left_inv`, `homEquiv₁.left_inv`
with the extra factor absorbed.

## Which data

As the node's proof finds (steps 4, 6, 8, 10, 12), only the LEFT triangle identity is used, the
zigzag through `e`: `leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv`, i.e.
`η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv` (Mathlib's
`Equivalence.left_triangle_hom`, `Adjunction.left_triangle`); the right triangle is not needed. The
general statements therefore take `η`, `ε` and this one identity as a hypothesis `hLT`, and the
section `Equivalence` specializes them to `e : X ≌ Y` with `η := e.unit`, `ε := e.counit`,
`hLT := e.left_triangle_hom`, which is the form the node states. (c) and (d) take `η`, resp. `ε`,
alone.

## Conventions

Composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the node's `f ⊙ g`); `≫` on 2-cells is
"then"; `◁`, `▷` the whiskerings; `α_`, `λ_`, `ρ_` the associator and unitors of `B`; `⊗≫` Mathlib's
coherent composition of 2-cells (`bicategoricalComp`), which inserts the structural 2-cells, and
`bicategory` the tactic that proves equalities of 2-cells differing by structural 2-cells
(`mathlib_bicategory_coherence`).

## Main declarations

In the namespace `CategoryTheory.Bicategory`:

* `whiskerRight_rightCancel η ε hLT θ : rightCancel η θ ▷ e = θ` (a);
* `whiskerLeft_leftCancel η ε hLT θ : e ◁ leftCancel ε θ = θ` (b);
* `rightCancel_whiskerRight η α : rightCancel η (α ▷ e) = α` (c);
* `leftCancel_whiskerLeft ε α : leftCancel ε (e ◁ α) = α` (d);
* `whiskerRightHomEquiv η ε hLT : (g ⟶ h) ≃ (g ≫ e ⟶ h ≫ e)`, `whiskerLeftHomEquiv η ε hLT :
  (g ⟶ h) ≃ (e ≫ g ⟶ e ≫ h)`: whiskering with `e`, with inverse the cancellation;
* `Equivalence.whiskerRight_rightCancel e θ`, `Equivalence.whiskerLeft_leftCancel e θ`,
  `Equivalence.rightCancel_whiskerRight e α`, `Equivalence.leftCancel_whiskerLeft e α`,
  `Equivalence.whiskerRightHomEquiv e`, `Equivalence.whiskerLeftHomEquiv e` for `e : X ≌ Y`, in
terms   of `Equivalence.rightCancel e`, `Equivalence.leftCancel e`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X}

section Converse

/-- Claim (c) of DAG node `lem_whisker_cancel_equivalence_section`: cancelling a whiskered 2-cell
gives it back, `rightCancel η (α ▷ e) = α`, for `α : g ⟶ h`, `g h : W ⟶ X`; only the invertibility
of `η` is used.

**Proof** (node step 2). Unfolding, `rightCancel η (α ▷ e) = (ρ_ g).inv ≫ g ◁ η.hom ≫ (α_ g e
e').inv ≫ (α ▷ e) ▷ e' ≫ (α_ h e e').hom ≫ h ◁ η.inv ≫ (ρ_ h).hom`. The naturality of the associator
(`associator_naturality_left`) cancels the two associators, leaving `g ◁ η.hom ≫ α ▷ (e ≫ e')` in
the middle; the interchange law (`whisker_exchange`) turns it into `α ▷ 𝟙 X ≫ h ◁ η.hom`; then
`h ◁ η.hom ≫ h ◁ η.inv = 𝟙` (`whiskerLeft_hom_inv`), and the naturality of the right unitor gives
`(ρ_ g).inv ≫ α ▷ 𝟙 X ≫ (ρ_ h).hom = α`. In Lean the structural rearrangements are the `bicategory`
tactic. ∎ -/
theorem rightCancel_whiskerRight (η : 𝟙 X ≅ e ≫ e') {g h : W ⟶ X} (α : g ⟶ h) :
    rightCancel η (α ▷ e) = α := by
  calc rightCancel η (α ▷ e)
      = 𝟙 _ ⊗≫ (g ◁ η.hom ≫ α ▷ (e ≫ e')) ⊗≫ h ◁ η.inv ⊗≫ 𝟙 _ := by
        dsimp only [rightCancel]; bicategory
    _ = 𝟙 _ ⊗≫ α ▷ 𝟙 X ⊗≫ (h ◁ η.hom ≫ h ◁ η.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = α := by rw [whiskerLeft_hom_inv]; bicategory

/-- Claim (d) of DAG node `lem_whisker_cancel_equivalence_section`: `leftCancel ε (e ◁ α) = α` for
`α : g ⟶ h`, `g h : Y ⟶ W`; only the invertibility of `ε` is used.

**Proof** (node step 3, the mirror of (c)). `leftCancel ε (e ◁ α) = (λ_ g).inv ≫ ε.inv ▷ g ≫
(α_ e' e g).hom ≫ e' ◁ (e ◁ α) ≫ (α_ e' e h).inv ≫ ε.hom ▷ h ≫ (λ_ h).hom`; by
`associator_naturality_right` the associators cancel, leaving `ε.inv ▷ g ≫ (e' ≫ e) ◁ α`; by the
interchange law this is `𝟙 Y ◁ α ≫ ε.inv ▷ h`; then `ε.inv ▷ h ≫ ε.hom ▷ h = 𝟙`
(`inv_hom_whiskerRight`) and the naturality of the left unitor gives
`(λ_ g).inv ≫ 𝟙 Y ◁ α ≫ (λ_ h).hom = α`. ∎ -/
theorem leftCancel_whiskerLeft (ε : e' ≫ e ≅ 𝟙 Y) {g h : Y ⟶ W} (α : g ⟶ h) :
    leftCancel ε (e ◁ α) = α := by
  calc leftCancel ε (e ◁ α)
      = 𝟙 _ ⊗≫ (ε.inv ▷ g ≫ (e' ≫ e) ◁ α) ⊗≫ ε.hom ▷ h ⊗≫ 𝟙 _ := by
        dsimp only [leftCancel]; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 Y ◁ α ⊗≫ (ε.inv ▷ h ≫ ε.hom ▷ h) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = α := by rw [inv_hom_whiskerRight]; bicategory

end Converse

section Section

/-- Claim (a) of DAG node `lem_whisker_cancel_equivalence_section`: whiskering the right
cancellation gives back the 2-cell, `rightCancel η θ ▷ e = θ` for `θ : g ≫ e ⟶ h ≫ e`,
`g h : W ⟶ X`, when `η`, `ε` satisfy the left triangle identity `hLT` (the node's (LT); for
`e : X ≌ Y` see `Equivalence.whiskerRight_rightCancel`).

**Proof** (node steps 4-7). Write `rightCancel η θ = P_g ≫ θ ▷ e' ≫ N_h` with
`P_g = (ρ_ g).inv ≫ g ◁ η.hom ≫ (α_ g e e').inv` and
`N_h = (α_ h e e').hom ≫ h ◁ η.inv ≫ (ρ_ h).hom`. Whiskering by `e` and rebracketing
(`comp_whiskerRight`, `whisker_assoc`, the pentagon and the triangle: the `bicategory` tactic),
`rightCancel η θ ▷ e = 𝟙 ⊗≫ g ◁ (η.hom ▷ e) ⊗≫ θ ▷ (e' ≫ e) ⊗≫ h ◁ (η.inv ▷ e) ⊗≫ 𝟙`.
Step 4: by (LT) rearranged, `η.inv ▷ e = (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv`
(cancel `η.hom ▷ e` on the left:
`η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv`), so `N_h ▷ e` becomes
`(α_ (h ≫ e) e' e).hom ≫ (h ≫ e) ◁ ε.hom ≫ (ρ_ (h ≫ e)).hom` up to structural
cells. Step 5: the interchange law `θ ▷ (e' ≫ e) ≫ (h ≫ e) ◁ ε.hom = (g ≫ e) ◁ ε.hom ≫ θ ▷ 𝟙 Y`
moves `θ` to the end. Step 6: what remains in front of `θ` is
`g ◁ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) = g ◁ ((λ_ e).hom ≫ (ρ_ e).inv)` by (LT), a
structural cell, which the unitors cancel. Step 7 is this assembly. (Steps 5-6 are Mathlib's
`Adjunction.homEquiv₂.left_inv` for the adjunction `(e, e', η, ε)`, redone here because of the
factor `N_h`.) ∎ -/
theorem whiskerRight_rightCancel (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {g h : W ⟶ X} (θ : g ≫ e ⟶ h ≫ e) :
    rightCancel η θ ▷ e = θ := by
  have hη : η.inv ▷ e = (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by
    rw [← cancel_epi (η.hom ▷ e), hom_inv_whiskerRight]
    calc 𝟙 (𝟙 X ≫ e) = ((λ_ e).hom ≫ (ρ_ e).inv) ≫ (ρ_ e).hom ≫ (λ_ e).inv := by simp
      _ = leftZigzag η.hom ε.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by rw [hLT]
      _ = _ := by bicategory
  calc rightCancel η θ ▷ e
      = 𝟙 _ ⊗≫ g ◁ (η.hom ▷ e) ⊗≫ θ ▷ (e' ≫ e) ⊗≫ h ◁ (η.inv ▷ e) ⊗≫ 𝟙 _ := by
        dsimp only [rightCancel]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (η.hom ▷ e) ⊗≫ (θ ▷ (e' ≫ e) ≫ (h ≫ e) ◁ ε.hom) ⊗≫ 𝟙 _ := by
        rw [hη]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η.hom ε.hom ⊗≫ θ := by
        rw [← whisker_exchange]; bicategory
    _ = θ := by rw [hLT]; bicategory

/-- Claim (b) of DAG node `lem_whisker_cancel_equivalence_section`: `e ◁ leftCancel ε θ = θ` for
`θ : e ≫ g ⟶ e ≫ h`, `g h : Y ⟶ W`, when `η`, `ε` satisfy the left triangle identity `hLT` (for
`e : X ≌ Y` see `Equivalence.whiskerLeft_leftCancel`).

**Proof** (node steps 8-11, the mirror of (a)). `leftCancel ε θ = M_g ≫ e' ◁ θ ≫ N'_h` with
`M_g = (λ_ g).inv ≫ ε.inv ▷ g ≫ (α_ e' e g).hom`, `N'_h = (α_ e' e h).inv ≫ ε.hom ▷ h ≫ (λ_ h).hom`;
whiskering by `e` and rebracketing, `e ◁ leftCancel ε θ = 𝟙 ⊗≫ (e ◁ ε.inv) ▷ g ⊗≫ (e ≫ e') ◁ θ ⊗≫
(e ◁ ε.hom) ▷ h ⊗≫ 𝟙`. Step 8: by (LT) rearranged,
`e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom` (cancel `e ◁ ε.hom` on the
right), so `e ◁ M_g` becomes `(λ_ (e ≫ g)).inv ≫ η.hom ▷ (e ≫ g) ≫ (α_ e e' (e ≫ g)).hom` up to
structural cells. Step 9: the interchange law `η.hom ▷ (e ≫ g) ≫ (e ≫ e') ◁ θ = 𝟙 X ◁ θ ≫
η.hom ▷ (e ≫ h)` moves `θ` to the front. Step 10: what remains after `θ` is
`(η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ▷ h = ((λ_ e).hom ≫ (ρ_ e).inv) ▷ h` by (LT), structural,
cancelled by the unitors. Step 11 is the assembly. (Steps 9-10 are Mathlib's
`Adjunction.homEquiv₁.left_inv`.) ∎ -/
theorem whiskerLeft_leftCancel (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {g h : Y ⟶ W} (θ : e ≫ g ⟶ e ≫ h) :
    e ◁ leftCancel ε θ = θ := by
  have hε : e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom := by
    rw [← cancel_mono (e ◁ ε.hom), whiskerLeft_inv_hom]
    calc 𝟙 (e ≫ 𝟙 Y) = (ρ_ e).hom ≫ (λ_ e).inv ≫ ((λ_ e).hom ≫ (ρ_ e).inv) := by simp
      _ = (ρ_ e).hom ≫ (λ_ e).inv ≫ leftZigzag η.hom ε.hom := by rw [hLT]
      _ = _ := by bicategory
  calc e ◁ leftCancel ε θ
      = 𝟙 _ ⊗≫ (e ◁ ε.inv) ▷ g ⊗≫ (e ≫ e') ◁ θ ⊗≫ (e ◁ ε.hom) ▷ h ⊗≫ 𝟙 _ := by
        dsimp only [leftCancel]; bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ▷ (e ≫ g) ≫ (e ≫ e') ◁ θ) ⊗≫ (e ◁ ε.hom) ▷ h ⊗≫ 𝟙 _ := by
        rw [hε]; bicategory
    _ = θ ⊗≫ leftZigzag η.hom ε.hom ▷ h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = θ := by rw [hLT]; bicategory

/-- Whiskering on the right with the adjoint equivalence 1-cell `e` is a bijection on 2-cells,
`(g ⟶ h) ≃ (g ≫ e ⟶ h ≫ e)`, with inverse the right cancellation `rightCancel η` (DAG node
`lem_whisker_cancel_equivalence_section`, step 12: `− ▷ e` is fully faithful on hom-categories);
`left_inv` is (c), `right_inv` is (a). -/
@[simps]
def whiskerRightHomEquiv (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) (g h : W ⟶ X) :
    (g ⟶ h) ≃ (g ≫ e ⟶ h ≫ e) where
  toFun α := α ▷ e
  invFun θ := rightCancel η θ
  left_inv α := rightCancel_whiskerRight η α
  right_inv θ := whiskerRight_rightCancel η ε hLT θ

/-- Whiskering on the left with the adjoint equivalence 1-cell `e` is a bijection on 2-cells,
`(g ⟶ h) ≃ (e ≫ g ⟶ e ≫ h)`, with inverse the left cancellation `leftCancel ε` (DAG node
`lem_whisker_cancel_equivalence_section`, step 12); `left_inv` is (d), `right_inv` is (b). -/
@[simps]
def whiskerLeftHomEquiv (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) (g h : Y ⟶ W) :
    (g ⟶ h) ≃ (e ≫ g ⟶ e ≫ h) where
  toFun α := e ◁ α
  invFun θ := leftCancel ε θ
  left_inv α := leftCancel_whiskerLeft ε α
  right_inv θ := whiskerLeft_leftCancel η ε hLT θ

end Section

namespace Equivalence

variable (e : X ≌ Y)

/-- Claim (a) of DAG node `lem_whisker_cancel_equivalence_section` for an adjoint equivalence
`e : X ≌ Y` (`mathlib_bicategory_equivalence`): `e.rightCancel θ ▷ e.hom = θ`, from
`whiskerRight_rightCancel` with `η := e.unit`, `ε := e.counit` and the left triangle identity
`e.left_triangle_hom`. -/
theorem whiskerRight_rightCancel {g h : W ⟶ X} (θ : g ≫ e.hom ⟶ h ≫ e.hom) :
    e.rightCancel θ ▷ e.hom = θ :=
  Bicategory.whiskerRight_rightCancel e.unit e.counit e.left_triangle_hom θ

/-- Claim (b) of DAG node `lem_whisker_cancel_equivalence_section` for `e : X ≌ Y`:
`e.hom ◁ e.leftCancel θ = θ`, from `whiskerLeft_leftCancel` with `e.left_triangle_hom`. -/
theorem whiskerLeft_leftCancel {g h : Y ⟶ W} (θ : e.hom ≫ g ⟶ e.hom ≫ h) :
    e.hom ◁ e.leftCancel θ = θ :=
  Bicategory.whiskerLeft_leftCancel e.unit e.counit e.left_triangle_hom θ

/-- Claim (c) of DAG node `lem_whisker_cancel_equivalence_section` for `e : X ≌ Y`:
`e.rightCancel (α ▷ e.hom) = α`. -/
theorem rightCancel_whiskerRight {g h : W ⟶ X} (α : g ⟶ h) :
    e.rightCancel (α ▷ e.hom) = α :=
  Bicategory.rightCancel_whiskerRight e.unit α

/-- Claim (d) of DAG node `lem_whisker_cancel_equivalence_section` for `e : X ≌ Y`:
`e.leftCancel (e.hom ◁ α) = α`. -/
theorem leftCancel_whiskerLeft {g h : Y ⟶ W} (α : g ⟶ h) :
    e.leftCancel (e.hom ◁ α) = α :=
  Bicategory.leftCancel_whiskerLeft e.counit α

/-- `− ▷ e.hom : (g ⟶ h) ≃ (g ≫ e.hom ⟶ h ≫ e.hom)` with inverse `e.rightCancel`, for `e : X ≌ Y`
(DAG node `lem_whisker_cancel_equivalence_section`, step 12). -/
abbrev whiskerRightHomEquiv (g h : W ⟶ X) : (g ⟶ h) ≃ (g ≫ e.hom ⟶ h ≫ e.hom) :=
  Bicategory.whiskerRightHomEquiv e.unit e.counit e.left_triangle_hom g h

/-- `e.hom ◁ − : (g ⟶ h) ≃ (e.hom ≫ g ⟶ e.hom ≫ h)` with inverse `e.leftCancel`, for `e : X ≌ Y`
(DAG node `lem_whisker_cancel_equivalence_section`, step 12). -/
abbrev whiskerLeftHomEquiv (g h : Y ⟶ W) : (g ⟶ h) ≃ (e.hom ≫ g ⟶ e.hom ≫ h) :=
  Bicategory.whiskerLeftHomEquiv e.unit e.counit e.left_triangle_hom g h

end Equivalence

end CategoryTheory.Bicategory
