import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Whiskering a 2-cell out of the unit 1-cell onto either side

In a bicategory `B`, for a 0-cell `X`, a 1-cell `g : X ⟶ X` and a 2-cell `β : 𝟙 X ⟶ g` out of the
unit 1-cell, whiskering `β` onto `g` from the right (after `(ρ_ g).inv : g ⟶ g ≫ 𝟙 X`) or from the
left (after `(λ_ g).inv : g ⟶ 𝟙 X ≫ g`) gives the same 2-cell `g ⟶ g ≫ g`, provided `β` is
invertible (an epimorphism in `B(X, X)` suffices):

`(ρ_ g).inv ≫ g ◁ β = (λ_ g).inv ≫ β ▷ g`.

Without the hypothesis one still has `β ≫ (ρ_ g).inv ≫ g ◁ β = β ≫ (λ_ g).inv ≫ β ▷ g` as 2-cells
`𝟙 X ⟶ g ≫ g`; the hypothesis is what cancels `β`.

Source: P. Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
line 1138, the sentence after the two β-pictures of lines 1100-1137), in the proof of the strictification theorem for Gray monoids: "the simple fact
that in any ordinary monoidal category, if `A → I` is an isomorphism with the monoidal unit, then
`A ≃ A ⊗ I → A ⊗ A = A ≃ I ⊗ A → A ⊗ A`. Here we apply it to the isomorphism `β` in the monoidal
category `M(R, R)`"; stated there, not proved. The monoidal category is the endomorphism category
`B(X, X)` of a 0-cell (`CategoryTheory.EndMonoidal`); the statement is given here directly in the
bicategory, so that it applies to `B(X, X)` without importing `Mathlib.CategoryTheory.Bicategory.End`
(whose instance makes `◁`, `▷` ambiguous on 2-cells). DAG node `lem_unit_cell_whisker_either_side`;
used by `pstragowski_thm_strictification_gray_case`, step 6, for the cusp isomorphism
`β : U_R ⟹ g`.

Not in Mathlib (v4.35.0): `Mathlib/CategoryTheory/Bicategory/Basic.lean` has the ingredients
(`whisker_exchange`, `leftUnitor_inv_naturality`, `rightUnitor_inv_naturality`, `unitors_inv_equal`)
and `Mathlib/CategoryTheory/Monoidal/Category.lean` has the two halves of the monoidal analogue
(`rightUnitor_inv_comp_tensorHom`, `leftUnitor_inv_comp_tensorHom`), but not the identity itself.

## Main statements

* `CategoryTheory.Bicategory.comp_rightUnitor_inv_whiskerLeft_eq`: the unconditional form.
* `CategoryTheory.Bicategory.rightUnitor_inv_whiskerLeft_eq_leftUnitor_inv_whiskerRight`: the form
  with `β` invertible, the node's statement. Both are proved.

Conventions: composition of 2-cells is diagrammatic, `f ≫ g` = "`f` then `g`"; `g ◁ β` and `β ▷ g`
are the whiskerings `id_g ⊙ β` and `β ⊙ id_g`; `λ_`, `ρ_` the unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {X : B} {g : X ⟶ X}

/-- The unconditional form of Pstrągowski's "simple fact" (DAG node
`lem_unit_cell_whisker_either_side`, steps 1-2): for any 2-cell `β : 𝟙 X ⟶ g` out of the unit
1-cell, `β ≫ (ρ_ g).inv ≫ g ◁ β = β ≫ (λ_ g).inv ≫ β ▷ g` as 2-cells `𝟙 X ⟶ g ≫ g`.

**Proof.** By naturality of the right unitor at `β` (`rightUnitor_inv_naturality`),
`β ≫ (ρ_ g).inv = (ρ_ (𝟙 X)).inv ≫ β ▷ 𝟙 X`; by the interchange law (`whisker_exchange`, the two
copies of `β` acting on the two factors of `𝟙 X ≫ 𝟙 X`), `β ▷ 𝟙 X ≫ g ◁ β = 𝟙 X ◁ β ≫ β ▷ g`; the
two unitors of the unit 1-cell agree, `(ρ_ (𝟙 X)).inv = (λ_ (𝟙 X)).inv` (`unitors_inv_equal`); and by
naturality of the left unitor at `β` (`leftUnitor_inv_naturality`),
`(λ_ (𝟙 X)).inv ≫ 𝟙 X ◁ β = β ≫ (λ_ g).inv`. Chaining: `β ≫ (ρ_ g).inv ≫ g ◁ β =
(ρ_ (𝟙 X)).inv ≫ β ▷ 𝟙 X ≫ g ◁ β = (ρ_ (𝟙 X)).inv ≫ 𝟙 X ◁ β ≫ β ▷ g = (λ_ (𝟙 X)).inv ≫ 𝟙 X ◁ β ≫ β ▷ g =
β ≫ (λ_ g).inv ≫ β ▷ g`. -/
theorem comp_rightUnitor_inv_whiskerLeft_eq (β : 𝟙 X ⟶ g) :
    β ≫ (ρ_ g).inv ≫ g ◁ β = β ≫ (λ_ g).inv ≫ β ▷ g :=
  calc β ≫ (ρ_ g).inv ≫ g ◁ β
      = (ρ_ (𝟙 X)).inv ≫ β ▷ 𝟙 X ≫ g ◁ β := by
        rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc]
    _ = (ρ_ (𝟙 X)).inv ≫ 𝟙 X ◁ β ≫ β ▷ g := by rw [whisker_exchange]
    _ = (λ_ (𝟙 X)).inv ≫ 𝟙 X ◁ β ≫ β ▷ g := by rw [unitors_inv_equal]
    _ = β ≫ (λ_ g).inv ≫ β ▷ g := by
        rw [← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

/-- Pstrągowski's "simple fact" in a bicategory (arXiv:1411.6691, line 1138, the sentence after the two β-pictures of lines 1100-1137; DAG node
`lem_unit_cell_whisker_either_side`): for an invertible 2-cell `β : 𝟙 X ⟶ g` out of the unit 1-cell,
whiskering `β` onto `g` from the right or from the left gives the same 2-cell `g ⟶ g ≫ g`:
`(ρ_ g).inv ≫ g ◁ β = (λ_ g).inv ≫ β ▷ g`. In the monoidal category `B(X, X)` this is
"`A ≃ A ⊗ I → A ⊗ A = A ≃ I ⊗ A → A ⊗ A`" for the isomorphism `β : I → A`.

**Proof** (step 2 of the node): the unconditional identity `comp_rightUnitor_inv_whiskerLeft_eq`
reads `β ≫ ((ρ_ g).inv ≫ g ◁ β) = β ≫ ((λ_ g).inv ≫ β ▷ g)`, and `β`, an isomorphism, is an
epimorphism in `B(X, X)`, so it cancels on the left (`cancel_epi`). -/
theorem rightUnitor_inv_whiskerLeft_eq_leftUnitor_inv_whiskerRight (β : 𝟙 X ⟶ g) [IsIso β] :
    (ρ_ g).inv ≫ g ◁ β = (λ_ g).inv ≫ β ▷ g :=
  (cancel_epi β).mp (comp_rightUnitor_inv_whiskerLeft_eq β)

end CategoryTheory.Bicategory
