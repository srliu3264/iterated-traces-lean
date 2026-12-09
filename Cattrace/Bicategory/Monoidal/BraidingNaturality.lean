import Cattrace.Bicategory.Monoidal.Braided

/-!
# The naturality 2-cells of the braiding are natural in 2-cells

Let `B` be a braided monoidal bicategory (`Cattrace.BraidedMonoidalBicategoryStruct`; DAG node
`def_braided_monoidal_bicategory`), with braiding `b : ⊗ ⇒ ⊗ ∘ swap`, a pseudonatural adjoint
equivalence (`Cattrace.Pseudofunctor.AdjEquiv`, DAG node `def_pseudonatural_adjoint_equivalence`)
whose underlying strong transformation has components `braid X Y : X ⊗ Y ⟶ Y ⊗ X` and naturality
2-isomorphisms `braidNat f g : (f ⊗ₘ g) ≫ braid X' Y' ≅ braid X Y ≫ (g ⊗ₘ f)` at a 1-cell `(f, g)` of
`B × B` (Mathlib's direction; the paper's and Stay's `b_{(f,g)}`). This module states and proves
that these 2-cells are natural in the 2-cells `(α, β)`: for `α : f ⟶ f₁` and `β : g ⟶ g₁`,

`(α ⊗ β) ▷ b_{X',Y'} ≫ b_{(f₁,g₁)} = b_{(f,g)} ≫ b_{X,Y} ◁ (β ⊗ α)`,

where `α ⊗ β` is the action of the tensor pseudofunctor on the 2-cell `(α, β)` of `B × B`, written
`(tensorFun B).map₂ (α ×ₘ β)` as in `Cattrace.Bicategory.Monoidal.Braided`; and the same for the
inverse 2-cells.

DAG node `lem_braiding_naturality_2cell_natural`. Source: Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`),
Definition 6.10, lines 1054-1056 ("an adjoint equivalence `b : A ⊗ B → B ⊗ A` pseudonatural in `A`
and `B`"), and Stay, *Compact closed bicategories* (`literature/stay-compact-closed-bicategories/src/ccb.tex`
lines 1120-1121); neither writes the naturality in 2-cells, which is an axiom of a (strong)
transformation: Leinster, *Basic bicategories* (`literature/leinster-basic-bicategories/src/main.tex`
§1.2 'Transformations', lines 689-751; Leinster's `σ_f` is the inverse of Mathlib's naturality
2-cell), in Mathlib the structure field `Pseudofunctor.StrongTrans.naturality_naturality`
(`Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Pseudo.lean`). It is used wherever a 1-cell
crosses a braiding in the proofs of Theorem 6.18 (DAG nodes `lem_penumbra_maps_B_natural`,
`def_3_fold_twisting_map`, `lem_unit_endomorphism_braiding_comparison`, ...).

## Main declarations

* `Cattrace.BraidedMonoidalBicategory.braidNat_natural α β`: the naturality of `braidNat` in `(α, β)`;
* `Cattrace.BraidedMonoidalBicategory.braidNat_natural_inv α β`: the same for the inverse 2-cells,
  `b_{X,Y} ◁ (β ⊗ α) ≫ b_{(f₁,g₁)}⁻¹ = b_{(f,g)}⁻¹ ≫ (α ⊗ β) ▷ b_{X',Y'}`.

Both carry `@[reassoc]`.

## Conventions

Composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the node's `f ⊙ g`), `≫` on 2-cells is "then"
(the node's `;`), `◁` and `▷` are the whiskerings. The 2-cells of the product bicategory `B × B` are
pairs `α ×ₘ β`; the swap pseudofunctor sends `α ×ₘ β` to `β ×ₘ α`, so the target `⊗ ∘ swap` of the
braiding (`braidTarget`) acts on `α ×ₘ β` by `(tensorFun B).map₂ (β ×ₘ α)`, definitionally.

The module also holds the **unit axiom** of the braiding (Mathlib's `StrongTrans.naturality_id` for
`(braidEquiv B).hom`; DAG node `mathlib_pseudonatural_transformation_unit_axiom`): `braidNat_id_id`, and the two
forms solved for `b_{(U_X,U_Y)}` and for its inverse, `braidNat_id_id_hom` and `braidNat_id_id_inv`. They were
proved by G4 in `Cattrace.Paper.PenumbraBP7`/`PenumbraBP8` and by G3 in `Cattrace.Paper.ShadowTriangleRotationUpper`
and moved here 2026-10-25 so that one copy serves the penumbra and the shadow modules
(`coord/changes/braidNat_id_id_move.md`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The naturality 2-cells of the braiding are natural in 2-cells: for `α : f ⟶ f₁` in `B(X, X')`
and `β : g ⟶ g₁` in `B(Y, Y')`,
`(α ⊗ β) ▷ b_{X',Y'} ≫ b_{(f₁,g₁)} = b_{(f,g)} ≫ b_{X,Y} ◁ (β ⊗ α)` as 2-cells
`(f ⊗ g) ≫ b_{X',Y'} ⟶ b_{X,Y} ≫ (g₁ ⊗ f₁)` (DAG node `lem_braiding_naturality_2cell_natural`,
steps 1-3; Leinster §1.2, the naturality of the transformation's 2-cell data).

**Proof.** The braiding is the pseudonatural adjoint equivalence `braidEquiv B` from `⊗ = tensorFun B`
to `⊗ ∘ swap = braidTarget B (tensorFun B)` (step 1); its underlying strong transformation
`(braidEquiv B).hom` has `app (X, Y) = braid X Y` and `naturality (f ×ₘ g) = braidNat f g`. The axiom
`StrongTrans.naturality_naturality` of that transformation at the 2-cell `α ×ₘ β : f ×ₘ g ⟶ f₁ ×ₘ g₁`
of `B × B` reads `⊗.map₂ (α ×ₘ β) ▷ braid X' Y' ≫ (braidNat f₁ g₁).hom = (braidNat f g).hom ≫
braid X Y ◁ (⊗ ∘ swap).map₂ (α ×ₘ β)` (step 3), and `(⊗ ∘ swap).map₂ (α ×ₘ β) = ⊗.map₂ (swap.map₂ (α ×ₘ β))
= ⊗.map₂ (β ×ₘ α)` definitionally, since a composite pseudofunctor acts on 2-cells by acting twice
and `Prod.swap` exchanges the components (step 2). ∎ -/
@[reassoc]
theorem braidNat_natural {X X' Y Y' : B} {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} (α : f ⟶ f₁) (β : g ⟶ g₁) :
    (tensorFun B).map₂ (α ×ₘ β) ▷ braid X' Y' ≫ (braidNat f₁ g₁).hom =
      (braidNat f g).hom ≫ braid X Y ◁ (tensorFun B).map₂ (β ×ₘ α) := by
  have h := (braidEquiv B).hom.naturality_naturality (a := (X, Y)) (b := (X', Y'))
    (f := f ×ₘ g) (g := f₁ ×ₘ g₁) (α ×ₘ β)
  exact h

/-- The inverse form of `braidNat_natural`: `b_{X,Y} ◁ (β ⊗ α) ≫ b_{(f₁,g₁)}⁻¹ = b_{(f,g)}⁻¹ ≫
(α ⊗ β) ▷ b_{X',Y'}` as 2-cells `b_{X,Y} ≫ (g ⊗ f) ⟶ (f₁ ⊗ g₁) ≫ b_{X',Y'}` (DAG node
`lem_braiding_naturality_2cell_natural`, step 4).

**Proof.** Compose both sides of `braidNat_natural α β` with `(braidNat f g).inv` on the left and
`(braidNat f₁ g₁).inv` on the right and cancel `(braidNat f₁ g₁).hom ≫ (braidNat f₁ g₁).inv` and
`(braidNat f g).inv ≫ (braidNat f g).hom` (`Iso.comp_inv_eq`, `Iso.inv_hom_id_assoc`). ∎ -/
@[reassoc]
theorem braidNat_natural_inv {X X' Y Y' : B} {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} (α : f ⟶ f₁)
    (β : g ⟶ g₁) :
    braid X Y ◁ (tensorFun B).map₂ (β ×ₘ α) ≫ (braidNat f₁ g₁).inv =
      (braidNat f g).inv ≫ (tensorFun B).map₂ (α ×ₘ β) ▷ braid X' Y' := by
  rw [Iso.comp_inv_eq, Category.assoc, braidNat_natural, Iso.inv_hom_id_assoc]

/-- **The unit axiom of the pseudonatural braiding at `(X, Y)`** (DAG node
`mathlib_pseudonatural_transformation_unit_axiom` for `b`; Mathlib's `StrongTrans.naturality_id`): carrying the pair
of unit 1-cells `(U_X, U_Y)` across `b_{X,Y}` by the pseudonaturality 2-cell `b_{(U_X,U_Y)}` and absorbing it by the
unit constraint `ι_{Y,X}` of `⊗ ∘ swap` equals absorbing it first by `ι_{X,Y}` and then the unitors of `B`:
`b_{(U_X,U_Y)} ; (b ◁ ι_{Y,X}) = (ι_{X,Y} ▷ b) ; l_b ; r_b⁻¹` as 2-cells `(U_X ⊗ U_Y) ⊙ b ⇒ b ⊙ U_{Y ⊗ X}`.

**Proof.** `StrongTrans.naturality_id` for the strong transformation `(braidEquiv B).hom : ⊗ ⇒ ⊗ ∘ swap` at the
0-cell `(X, Y)` of `B × B`: `naturality (𝟙 (X, Y))` is `braidNat (𝟙 X) (𝟙 Y)` (the unit 1-cell of the product
bicategory is the pair of unit 1-cells), the source constraint `(tensorFun B).mapId (X, Y)` is `ι_{X,Y}`, and the
target constraint is that of the composite `swap.toPseudofunctor.comp (tensorFun B)`,
`(tensorFun B).map₂Iso (swap.mapId (X, Y)) ≪≫ (tensorFun B).mapId (Y, X)` (`Pseudofunctor.comp_mapId`), whose
first factor is the identity because `swap` is strict (`eqToIso rfl`). ∎ (G4's lemma of
`Cattrace.Paper.PenumbraBP7`, step 7 there, moved here 2026-10-25; `coord/changes/braidNat_id_id_move.md`.) -/
theorem braidNat_id_id (X Y : B) :
    (braidNat (𝟙 X) (𝟙 Y)).hom ≫ braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  have e : ((braidTarget B (tensorFun B)).mapId (X, Y)).hom = ((tensorFun B).mapId (Y, X)).hom := by
    show (tensorFun B).map₂ (eqToHom rfl) ≫ ((tensorFun B).mapId (Y, X)).hom =
      ((tensorFun B).mapId (Y, X)).hom
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, Category.id_comp]
  have h := (braidEquiv B).hom.naturality_id (X, Y)
  rw [e] at h
  exact h

/-- `braidNat_id_id`, solved for `b_{(U_X,U_Y)}`:
`b_{(U_X,U_Y)} = (ι_{X,Y} ▷ b) ; l_b ; r_b⁻¹ ; (b ◁ ι_{Y,X}⁻¹)` (compose both sides of `braidNat_id_id` with
`b ◁ ι_{Y,X}⁻¹`, `cancel_mono`). -/
theorem braidNat_id_id_hom (X Y : B) :
    (braidNat (𝟙 X) (𝟙 Y)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv ≫
        braid X Y ◁ ((tensorFun B).mapId (Y, X)).inv := by
  rw [← cancel_mono (braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom), braidNat_id_id]
  simp

/-- **The unit axiom of the pseudonatural braiding at `(X, Y)`, inverse form**: carrying the pair of unit 1-cells
`(U_Y, U_X)` back across `b_{X,Y}` by `b_{(U_X,U_Y)}⁻¹` is "erase them by the unit constraint `ι_{Y,X}` of
`⊗ ∘ swap` and the unitors of `B`, re-create them by `ι_{X,Y}⁻¹`":
`b_{(U_X,U_Y)}⁻¹ = (b ◁ ι_{Y,X}) ; r_b ; l_b⁻¹ ; (ι_{X,Y}⁻¹ ▷ b)` as 2-cells `b ⊙ (U_Y ⊗ U_X) ⇒ (U_X ⊗ U_Y) ⊙ b`
(the inverse of `braidNat_id_id_hom`: `cancel_epi` by `b_{(U_X,U_Y)}` and `Iso.hom_inv_id`). G4's lemma of
`Cattrace.Paper.PenumbraBP8`, step 3 there, moved here 2026-10-25. -/
theorem braidNat_id_id_inv (X Y : B) :
    (braidNat (𝟙 X) (𝟙 Y)).inv =
      braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom ≫ (ρ_ (braid X Y)).hom ≫ (λ_ (braid X Y)).inv ≫
        ((tensorFun B).mapId (X, Y)).inv ▷ braid X Y := by
  rw [← cancel_epi (braidNat (𝟙 X) (𝟙 Y)).hom, Iso.hom_inv_id, braidNat_id_id_hom]
  simp

end Cattrace.BraidedMonoidalBicategory
