import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.CommSq

/-!
# Transport squares: how an isomorphism carries a morphism along

DAG node `lem_transport_square_calculus` (an agent's lemma, general category theory that Mathlib does not
state in this form). Composition is diagrammatic (`f ≫ g` is "`f` then `g`").

Two isomorphisms `e : X ≅ Y`, `e' : X' ≅ Y'` of a category *transport* a morphism `ξ : X ⟶ X'` to
`ζ : Y ⟶ Y'` when the square `ξ ≫ e'.hom = e.hom ≫ ζ` commutes (`Transports e e' ξ ζ`; Mathlib's
`CommSq ξ e.hom e'.hom ζ`). The notion is the naturality of a family of isomorphisms `e` at the morphism
`ξ`: a natural isomorphism `e : F ≅ G` transports `F.map ξ` to `G.map ξ` by its components. This module
proves the rules by which transport squares are assembled, so that the naturality of a long composite of
cells can be proved cell by cell:

* in any category: `refl`, `id`, `trans` (composing the isomorphisms), `comp` (composing the morphisms),
  `symm` (the inverses transport back), `map` (a functor preserves transport squares), `prod` (pairs in a
  product category), and the two readings of the square (`source_eq`, `target_eq`). This part is Mathlib's
  `CategoryTheory.CommSq` (`Mathlib/CategoryTheory/CommSq.lean`) in another dress: `Transports e e' ξ ζ` is
  `CommSq ξ e.hom e'.hom ζ` (`Transports.commSq`, `Transports.of_commSq`), `trans` and `comp` are
  `CommSq.horiz_comp` and `CommSq.vert_comp`, `symm` is `CommSq.vert_inv` with `horiz_inv`, `map` is
  `Functor.map_commSq`; they are restated here with the isomorphisms as arguments so that `symm`, `whiskerLeft`,
  `bicategoricalIsoComp` and the cell lemmas of the library compose by `exact` with no bookkeeping;
* in a bicategory, for 2-cells of a hom-category: `whiskerLeft`, `whiskerRight` (a square whiskered by a
  1-cell is a square), `whiskerLeft_exchange`, `whiskerRight_exchange` (a cell on one factor transports a
  2-cell on the other factor to itself: the interchange law, `mathlib_whisker_exchange`), their combinations
  `whiskerLeft₂`, `whiskerRight₂`, and `bicategoricalIsoComp` (gluing by `≪⊗≫`: the two factors transport
  and so does the structural isomorphism `⊗𝟙` inserted between them, a hypothesis the `bicategory` tactic
  closes, `mathlib_bicategory_coherence`);
* for a pseudofunctor `F`: `map₂` (`F.map₂Iso` preserves transport squares); for a strong (pseudonatural)
  transformation `σ`: `naturality` (its naturality 2-cells transport `F.map₂ θ ▷ σ_b` to `σ_a ◁ G.map₂ θ`,
  the axiom `StrongTrans.naturality_naturality`, `mathlib_pseudonatural_transformation`).

Source: the naturality of a composite of natural isomorphisms is proved componentwise in every text; the
rules above are the componentwise form of the composition of natural transformations, of their whiskering
by functors (Mathlib `whiskerLeft`, `whiskerRight` of natural transformations) and of the interchange law
of a bicategory (Leinster, *Basic bicategories*, §1.0; Mathlib `Bicategory.whisker_exchange`).
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

section Category

variable {C : Type u₁} [Category.{v₁} C]

/-- The isomorphisms `e : X ≅ Y` and `e' : X' ≅ Y'` transport the morphism `ξ : X ⟶ X'` to `ζ : Y ⟶ Y'`:
the square `ξ ≫ e'.hom = e.hom ≫ ζ` commutes (Mathlib's `CommSq ξ e.hom e'.hom ζ`). When `e` is the
component of a natural isomorphism at `X` and `e'` its component at `X'`, this is its naturality at `ξ`. -/
def Transports {X X' Y Y' : C} (e : X ≅ Y) (e' : X' ≅ Y') (ξ : X ⟶ X') (ζ : Y ⟶ Y') : Prop :=
  ξ ≫ e'.hom = e.hom ≫ ζ

namespace Transports

variable {X X' X'' Y Y' Y'' Z Z' : C}

/-- The equation a transport square stands for. -/
theorem eq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    ξ ≫ e'.hom = e.hom ≫ ζ := h

/-- A commuting square is a transport square. -/
theorem of_eq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : ξ ≫ e'.hom = e.hom ≫ ζ) :
    Transports e e' ξ ζ := h

/-- A transport square is a commutative square in Mathlib's sense: `CommSq ξ e.hom e'.hom ζ`. -/
theorem commSq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    CommSq ξ e.hom e'.hom ζ := ⟨h⟩

/-- A commutative square `CommSq ξ e.hom e'.hom ζ` whose vertical sides are isomorphisms is a transport
square. -/
theorem of_commSq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : CommSq ξ e.hom e'.hom ζ) :
    Transports e e' ξ ζ := h.w

/-- The transported morphism is the conjugate `e⁻¹ ≫ ξ ≫ e'`. -/
theorem target_eq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    ζ = e.inv ≫ ξ ≫ e'.hom := by
  rw [h.eq, Iso.inv_hom_id_assoc]

/-- The transported morphism determines the original one: `ξ = e ≫ ζ ≫ e'⁻¹`. -/
theorem source_eq {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    ξ = e.hom ≫ ζ ≫ e'.inv := by
  rw [← Category.assoc, ← h.eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identity isomorphisms transport every morphism to itself. -/
theorem refl (ξ : X ⟶ X') : Transports (Iso.refl X) (Iso.refl X') ξ ξ := by
  simp [Transports]

/-- The isomorphisms `eqToIso p`, `eqToIso p'` of proofs `p : X = X`, `p' : X' = X'` are identities and
transport every morphism to itself. -/
theorem eqToIso (p : X = X) (p' : X' = X') (ξ : X ⟶ X') :
    Transports (CategoryTheory.eqToIso p) (CategoryTheory.eqToIso p') ξ ξ := by
  rw [eqToIso_refl, eqToIso_refl]; exact refl ξ

/-- Every isomorphism transports the identity to the identity. -/
theorem id (e : X ≅ Y) : Transports e e (𝟙 X) (𝟙 Y) := by
  simp [Transports]

/-- Composing the isomorphisms: `e₁ ≪≫ e₂` transports `ξ` to what `e₂` makes of what `e₁` makes of it. -/
theorem trans {e₁ : X ≅ Y} {e₁' : X' ≅ Y'} {e₂ : Y ≅ Z} {e₂' : Y' ≅ Z'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'}
    {ω : Z ⟶ Z'} (h₁ : Transports e₁ e₁' ξ ζ) (h₂ : Transports e₂ e₂' ζ ω) :
    Transports (e₁ ≪≫ e₂) (e₁' ≪≫ e₂') ξ ω := by
  unfold Transports at *
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- Composing the morphisms: two adjacent squares make one. -/
theorem comp {e : X ≅ Y} {e' : X' ≅ Y'} {e'' : X'' ≅ Y''} {ξ : X ⟶ X'} {ξ' : X' ⟶ X''} {ζ : Y ⟶ Y'}
    {ζ' : Y' ⟶ Y''} (h : Transports e e' ξ ζ) (h' : Transports e' e'' ξ' ζ') :
    Transports e e'' (ξ ≫ ξ') (ζ ≫ ζ') := by
  unfold Transports at *
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

/-- The inverse isomorphisms transport back. -/
theorem symm {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    Transports e.symm e'.symm ζ ξ := by
  unfold Transports at *
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- A functor preserves transport squares. -/
theorem map {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'}
    {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    Transports (F.mapIso e) (F.mapIso e') (F.map ξ) (F.map ζ) := by
  unfold Transports at *
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, h, F.map_comp]

/-- Pairs of transport squares are transport squares of the product category. -/
theorem prod {D : Type u₂} [Category.{v₂} D] {P P' Q Q' : D} {e₁ : X ≅ Y} {e₁' : X' ≅ Y'} {e₂ : P ≅ Q}
    {e₂' : P' ≅ Q'} {ξ₁ : X ⟶ X'} {ζ₁ : Y ⟶ Y'} {ξ₂ : P ⟶ P'} {ζ₂ : Q ⟶ Q'}
    (h₁ : Transports e₁ e₁' ξ₁ ζ₁) (h₂ : Transports e₂ e₂' ξ₂ ζ₂) :
    Transports (e₁.prod e₂) (e₁'.prod e₂') (ξ₁ ×ₘ ξ₂) (ζ₁ ×ₘ ζ₂) := by
  unfold Transports at *
  exact Prod.ext h₁ h₂

end Transports

end Category

section Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B}

namespace Transports

/-- A transport square of 2-cells whiskered on the left by a 1-cell is a transport square. -/
theorem whiskerLeft (f : a ⟶ b) {X X' Y Y' : b ⟶ c} {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'}
    (h : Transports e e' ξ ζ) :
    Transports (whiskerLeftIso f e) (whiskerLeftIso f e') (f ◁ ξ) (f ◁ ζ) := by
  unfold Transports at *
  rw [whiskerLeftIso_hom, whiskerLeftIso_hom, ← whiskerLeft_comp, h, whiskerLeft_comp]

/-- A transport square of 2-cells whiskered on the right by a 1-cell is a transport square. -/
theorem whiskerRight {X X' Y Y' : a ⟶ b} {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'}
    (h : Transports e e' ξ ζ) (g : b ⟶ c) :
    Transports (whiskerRightIso e g) (whiskerRightIso e' g) (ξ ▷ g) (ζ ▷ g) := by
  unfold Transports at *
  rw [whiskerRightIso_hom, whiskerRightIso_hom, ← comp_whiskerRight, h, comp_whiskerRight]

/-- A cell `e` on the right factor transports a 2-cell `η` on the left factor to itself (the interchange
law `whisker_exchange`): `f ◁ e` and `f' ◁ e` transport `η ▷ X` to `η ▷ Y`. -/
theorem whiskerLeft_exchange {f f' : a ⟶ b} (η : f ⟶ f') {X Y : b ⟶ c} (e : X ≅ Y) :
    Transports (whiskerLeftIso f e) (whiskerLeftIso f' e) (η ▷ X) (η ▷ Y) := by
  unfold Transports
  rw [whiskerLeftIso_hom, whiskerLeftIso_hom]
  exact (whisker_exchange η e.hom).symm

/-- A cell `e` on the left factor transports a 2-cell `η` on the right factor to itself (the interchange
law): `e ▷ g` and `e ▷ g'` transport `X ◁ η` to `Y ◁ η`. -/
theorem whiskerRight_exchange {X Y : a ⟶ b} (e : X ≅ Y) {g g' : b ⟶ c} (η : g ⟶ g') :
    Transports (whiskerRightIso e g) (whiskerRightIso e g') (X ◁ η) (Y ◁ η) := by
  unfold Transports
  rw [whiskerRightIso_hom, whiskerRightIso_hom]
  exact whisker_exchange e.hom η

/-- `whiskerLeft` and `whiskerLeft_exchange` together: a 2-cell on the left factor followed by a
transported 2-cell on the right factor. -/
theorem whiskerLeft₂ {f f' : a ⟶ b} (η : f ⟶ f') {X X' Y Y' : b ⟶ c} {e : X ≅ Y} {e' : X' ≅ Y'}
    {ξ : X ⟶ X'} {ζ : Y ⟶ Y'} (h : Transports e e' ξ ζ) :
    Transports (whiskerLeftIso f e) (whiskerLeftIso f' e') (η ▷ X ≫ f' ◁ ξ) (η ▷ Y ≫ f' ◁ ζ) :=
  (whiskerLeft_exchange η e).comp (whiskerLeft f' h)

/-- `whiskerRight` and `whiskerRight_exchange` together: a transported 2-cell on the left factor followed
by a 2-cell on the right factor. -/
theorem whiskerRight₂ {X X' Y Y' : a ⟶ b} {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'}
    (h : Transports e e' ξ ζ) {g g' : b ⟶ c} (η : g ⟶ g') :
    Transports (whiskerRightIso e g) (whiskerRightIso e' g') (ξ ▷ g ≫ X' ◁ η) (ζ ▷ g ≫ Y' ◁ η) :=
  (whiskerRight h g).comp (whiskerRight_exchange e' η)

/-- Gluing by `≪⊗≫`: `e₁ ≪⊗≫ e₂` is `e₁ ≪≫ ⊗𝟙 ≪≫ e₂` with `⊗𝟙` the structural isomorphism that
bicategorical coherence inserts, so it transports `ξ` to `ω` as soon as `e₁` transports `ξ` to `ζ`, the
structural isomorphisms transport `ζ` to `ζ'` (the hypothesis `hj`, an equation between structural 2-cells
and the same whiskered 2-cell, which the `bicategory` tactic closes), and `e₂` transports `ζ'` to `ω`. -/
theorem bicategoricalIsoComp {X X' Y Y' Z Z' W W' : a ⟶ b} {e₁ : X ≅ Y} {e₁' : X' ≅ Y'} {e₂ : Z ≅ W}
    {e₂' : Z' ≅ W'} [BicategoricalCoherence Y Z] [BicategoricalCoherence Y' Z'] {ξ : X ⟶ X'}
    {ζ : Y ⟶ Y'} {ζ' : Z ⟶ Z'} {ω : W ⟶ W'} (h₁ : Transports e₁ e₁' ξ ζ)
    (hj : Transports (⊗𝟙 : Y ≅ Z) (⊗𝟙 : Y' ≅ Z') ζ ζ') (h₂ : Transports e₂ e₂' ζ' ω) :
    Transports (e₁ ≪⊗≫ e₂) (e₁' ≪⊗≫ e₂') ξ ω :=
  h₁.trans (hj.trans h₂)

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A pseudofunctor preserves transport squares of 2-cells: `F.map₂Iso e`, `F.map₂Iso e'` transport
`F.map₂ ξ` to `F.map₂ ζ`. -/
theorem map₂ (F : B ⥤ᵖ D) {X X' Y Y' : a ⟶ b} {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ⟶ X'} {ζ : Y ⟶ Y'}
    (h : Transports e e' ξ ζ) :
    Transports (F.map₂Iso e) (F.map₂Iso e') (F.map₂ ξ) (F.map₂ ζ) := by
  unfold Transports at *
  show F.map₂ ξ ≫ F.map₂ e'.hom = F.map₂ e.hom ≫ F.map₂ ζ
  rw [← F.map₂_comp, h, F.map₂_comp]

/-- The naturality 2-cells of a strong (pseudonatural) transformation `σ : F ⟶ G` at `f` and `g` transport
`F.map₂ θ ▷ σ_b` to `σ_a ◁ G.map₂ θ` for every 2-cell `θ : f ⟶ g`: the axiom
`StrongTrans.naturality_naturality` (`mathlib_pseudonatural_transformation`). -/
theorem naturality {F G : B ⥤ᵖ D} (σ : Pseudofunctor.StrongTrans F G) {f g : a ⟶ b} (θ : f ⟶ g) :
    Transports (σ.naturality f) (σ.naturality g) (F.map₂ θ ▷ σ.app b) (σ.app a ◁ G.map₂ θ) :=
  σ.naturality_naturality θ

end Transports

end Bicategory

end Cattrace
