import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The casts met when a Gray monoid's `− ⊗ Z` and `Z ⊗ −` act on whiskerings

DAG node `lem_gray_tensor_right_casts` (G1, 2026-10-25; agent-written while proving
`lem_gray_swallowtail_coev_through_phi`, `Cattrace.Bicategory.Monoidal.Gray.SwallowtailCoevThroughPhi`, whose
functor `Φ = (− ⊗ R) ⊙ (R ⊗ e)` is `tensorRight R` followed by a postcomposition). Source: Pstrągowski, *On
dualizable objects in monoidal bicategories*, Conventions, lines 207-209 (in a Gray monoid `− ⊗ Z` and `Z ⊗ −`
are strict, so that `f₁ ⊗ ⋯ ⊗ fₙ` is well defined); the cast form of these facts is the agent's.

## Statements

Two general facts of any bicategory (section `Bicategory`): whiskering a 2-cell on the left or on the right by a
cast 1-cell `eqToHom h` is injective (`eqToHom_whiskerLeft_injective`, `eqToHom_whiskerRight_injective`); these
are the faithfulness of the transports `l•_R ◁ −` and `− ▷ r_R` between `B(I ⊗ R, R)`, `B(R, R ⊗ I)` and `B(R, R)`
of the Swallowtail children (`lunitInv_eqToHom`, `runit_eqToHom`).

In a Gray monoid (`Cattrace.IsGrayMonoid`, `def_gray_monoid`; section `Gray`), for the pseudofunctors
`tensorRight Z = − ⊗ Z` and `tensorLeft Z = Z ⊗ −` of `Cattrace.Bicategory.Monoidal.TensorWith`
(`def_tensor_with_0_cell`):

* their composition constraints are casts: `((tensorRight Z).mapComp f g).hom = eqToHom (comp_tensorHom_id f g Z)`
  (`(f ⊙ g) ⊗ U_Z = (f ⊗ U_Z) ⊙ (g ⊗ U_Z)`), likewise `.inv`, and `tensorLeft` with `id_tensorHom_comp`
  (`tensorRight_mapComp_hom_eqToHom`, `tensorRight_mapComp_inv_eqToHom`, `tensorLeft_mapComp_hom_eqToHom`,
  `tensorLeft_mapComp_inv_eqToHom`);
* (GM0) for 2-cells: `− ⊗ U_Z` and `U_Z ⊗ −` carry a whiskering to a whiskering between those casts,
  `(f ◁ η) ⊗ U_Z = [cast] ; ((f ⊗ U_Z) ◁ (η ⊗ U_Z)) ; [cast]`, `(η ▷ h) ⊗ U_Z = [cast] ; ((η ⊗ U_Z) ▷ (h ⊗ U_Z)) ; [cast]`,
  and the mirrors `U_Z ⊗ (f ◁ η)`, `U_Z ⊗ (η ▷ h)` (`tensorRight_map₂_whiskerLeft`, `tensorRight_map₂_whiskerRight`,
  `tensorLeft_map₂_whiskerLeft`, `tensorLeft_map₂_whiskerRight`), where `η ⊗ U_Z := (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z))`
  and `U_Z ⊗ η := (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η)`.

## Proofs

The injectivities: `subst`, then `𝟙 a ◁ θ = l°_f ; θ ; l°_g⁻¹` (`id_whiskerLeft`), resp. `θ ▷ 𝟙 b = r°_f ; θ ; r°_g⁻¹`
(`whiskerRight_id`), and cancellation of the unitors. The constraint casts: `tensorRight_mapComp_hom` writes the
constraint as `⊗(1, l°_{U_Z}⁻¹) ; χ_{(f,U_Z),(g,U_Z)}`; the unitor is a cast in the strict `B`
(`Bicategory.Strict.leftUnitor_eqToIso`), `⊗` of an identity and a cast is a cast (`tensor_map₂_id_eqToHom`), the
tensorator at pairs with identity second components is the cast `IsGrayMonoid.tensor_mapComp_id_right`, and casts
compose (`eqToHom_trans`); mirrors with `rightUnitor_eqToIso`, `tensor_map₂_eqToHom_id`, `tensor_mapComp_id_left`.
The (GM0) statements: Mathlib's naturality of the composition constraint of a pseudofunctor,
`Pseudofunctor.map₂_whisker_left` / `map₂_whisker_right` for `tensorRight Z` / `tensorLeft Z`, whose constraints are
the casts above; the statement in `⊗ₘ`-form is definitionally the pseudofunctor's (`tensorRight_map`,
`tensorRight_map₂` are `rfl`), so the proof is `exact` after rewriting the constraints.

Conventions: composition is diagrammatic (`f ≫ g` is "`f` then `g`"); `f ⊗ₘ g` is the tensor of 1-cells,
`(tensorFun B).map₂ (η ×ₘ θ)` of 2-cells; `X ⊗ k := 𝟙 X ⊗ₘ k`, `f ⊗ Y := f ⊗ₘ 𝟙 Y`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering on the left by a cast 1-cell is injective on 2-cells (the transport `l•_R ◁ −` from `B(I ⊗ R, R)`
to `B(R, R)` of a Gray monoid, `lunitInv_eqToHom`, loses nothing). Proof: `subst`, then
`𝟙 a ◁ θ = l°_f ; θ ; l°_g⁻¹` (`id_whiskerLeft`) and cancellation of the unitors. -/
theorem eqToHom_whiskerLeft_injective {a a' b : B} (h : a = a') {f g : a' ⟶ b} {θ θ' : f ⟶ g}
    (e : eqToHom h ◁ θ = eqToHom h ◁ θ') : θ = θ' := by
  subst h
  rw [eqToHom_refl, id_whiskerLeft, id_whiskerLeft] at e
  exact (cancel_mono (λ_ g).inv).mp ((cancel_epi (λ_ f).hom).mp e)

/-- Whiskering on the right by a cast 1-cell is injective on 2-cells (the transport `− ▷ r_R` from
`B(R, R ⊗ I)` to `B(R, R)` of a Gray monoid, `runit_eqToHom`, loses nothing). Proof: the mirror of
`eqToHom_whiskerLeft_injective` with `θ ▷ 𝟙 b = r°_f ; θ ; r°_g⁻¹` (`whiskerRight_id`). -/
theorem eqToHom_whiskerRight_injective {a b b' : B} (h : b = b') {f g : a ⟶ b} {θ θ' : f ⟶ g}
    (e : θ ▷ eqToHom h = θ' ▷ eqToHom h) : θ = θ' := by
  subst h
  rw [eqToHom_refl, whiskerRight_id, whiskerRight_id] at e
  exact (cancel_mono (ρ_ g).inv).mp ((cancel_epi (ρ_ f).hom).mp e)

end Bicategory

section Gray

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-! ### The composition constraints of `− ⊗ Z` and `Z ⊗ −` are casts -/

set_option backward.isDefEq.respectTransparency false in
/-- In a Gray monoid the composition constraint `χ^Z_{f,g}` of `− ⊗ Z` is the cast
`(f ⊙ g) ⊗ U_Z = (f ⊗ U_Z) ⊙ (g ⊗ U_Z)` (`hom` part): `tensor_mapComp_id_right` and the strict left unitor
(`tensorRight_mapComp_hom`). -/
theorem tensorRight_mapComp_hom_eqToHom {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (Z : B) :
    ((tensorRight Z).mapComp f g).hom = eqToHom (comp_tensorHom_id f g Z) := by
  rw [tensorRight_mapComp_hom, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, tensor_map₂_id_eqToHom,
    IsGrayMonoid.tensor_mapComp_id_right, eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- `tensorRight_mapComp_hom_eqToHom`, `inv` part. -/
theorem tensorRight_mapComp_inv_eqToHom {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (Z : B) :
    ((tensorRight Z).mapComp f g).inv = eqToHom (comp_tensorHom_id f g Z).symm := by
  rw [tensorRight_mapComp_inv, IsGrayMonoid.tensor_mapComp_id_right, eqToIso.inv,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, tensor_map₂_id_eqToHom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- In a Gray monoid the composition constraint of `Z ⊗ −` is the cast `U_Z ⊗ (f ⊙ g) = (U_Z ⊗ f) ⊙ (U_Z ⊗ g)`
(`hom` part): `tensor_mapComp_id_left` and the strict right unitor (`tensorLeft_mapComp_hom`). -/
theorem tensorLeft_mapComp_hom_eqToHom (Z : B) {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorLeft Z).mapComp f g).hom = eqToHom (id_tensorHom_comp Z f g) := by
  rw [tensorLeft_mapComp_hom, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, tensor_map₂_eqToHom_id,
    IsGrayMonoid.tensor_mapComp_id_left, eqToIso.hom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- `tensorLeft_mapComp_hom_eqToHom`, `inv` part. -/
theorem tensorLeft_mapComp_inv_eqToHom (Z : B) {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorLeft Z).mapComp f g).inv = eqToHom (id_tensorHom_comp Z f g).symm := by
  rw [tensorLeft_mapComp_inv, IsGrayMonoid.tensor_mapComp_id_left, eqToIso.inv,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, tensor_map₂_eqToHom_id, eqToHom_trans]

/-! ### (GM0) for 2-cells: `− ⊗ Z` and `Z ⊗ −` on whiskerings -/

set_option backward.isDefEq.respectTransparency false in
/-- `(f ◁ η) ⊗ U_Z = [cast] ; ((f ⊗ U_Z) ◁ (η ⊗ U_Z)) ; [cast]`, the casts being `(f ⊙ g) ⊗ U_Z = (f ⊗ U_Z) ⊙ (g ⊗ U_Z)`:
the naturality of the composition constraint of `− ⊗ Z` (`Pseudofunctor.map₂_whisker_left`), whose constraints
are the casts `tensorRight_mapComp_hom_eqToHom`. -/
theorem tensorRight_map₂_whiskerLeft {X Y W : B} (f : X ⟶ Y) {g h : Y ⟶ W} (η : g ⟶ h) (Z : B) :
    (tensorFun B).map₂ ((f ◁ η) ×ₘ 𝟙 (𝟙 Z)) =
      eqToHom (comp_tensorHom_id f g Z) ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ≫
        eqToHom (comp_tensorHom_id f h Z).symm := by
  have e := (tensorRight Z).map₂_whisker_left f η
  rw [tensorRight_mapComp_hom_eqToHom, tensorRight_mapComp_inv_eqToHom] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- `(η ▷ h) ⊗ U_Z = [cast] ; ((η ⊗ U_Z) ▷ (h ⊗ U_Z)) ; [cast]` (`Pseudofunctor.map₂_whisker_right` of `− ⊗ Z`). -/
theorem tensorRight_map₂_whiskerRight {X Y W : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ W) (Z : B) :
    (tensorFun B).map₂ ((η ▷ h) ×ₘ 𝟙 (𝟙 Z)) =
      eqToHom (comp_tensorHom_id f h Z) ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ▷ (h ⊗ₘ 𝟙 Z) ≫
        eqToHom (comp_tensorHom_id g h Z).symm := by
  have e := (tensorRight Z).map₂_whisker_right η h
  rw [tensorRight_mapComp_hom_eqToHom, tensorRight_mapComp_inv_eqToHom] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- `U_Z ⊗ (f ◁ η) = [cast] ; ((U_Z ⊗ f) ◁ (U_Z ⊗ η)) ; [cast]`, the casts being `U_Z ⊗ (f ⊙ g) = (U_Z ⊗ f) ⊙ (U_Z ⊗ g)`
(`Pseudofunctor.map₂_whisker_left` of `Z ⊗ −`, `tensorLeft_mapComp_hom_eqToHom`). -/
theorem tensorLeft_map₂_whiskerLeft (Z : B) {X Y W : B} (f : X ⟶ Y) {g h : Y ⟶ W} (η : g ⟶ h) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (f ◁ η)) =
      eqToHom (id_tensorHom_comp Z f g) ≫ (𝟙 Z ⊗ₘ f) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η) ≫
        eqToHom (id_tensorHom_comp Z f h).symm := by
  have e := (tensorLeft Z).map₂_whisker_left f η
  rw [tensorLeft_mapComp_hom_eqToHom, tensorLeft_mapComp_inv_eqToHom] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- `U_Z ⊗ (η ▷ h) = [cast] ; ((U_Z ⊗ η) ▷ (U_Z ⊗ h)) ; [cast]` (`Pseudofunctor.map₂_whisker_right` of `Z ⊗ −`). -/
theorem tensorLeft_map₂_whiskerRight (Z : B) {X Y W : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ W) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (η ▷ h)) =
      eqToHom (id_tensorHom_comp Z f h) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η) ▷ (𝟙 Z ⊗ₘ h) ≫
        eqToHom (id_tensorHom_comp Z g h).symm := by
  have e := (tensorLeft Z).map₂_whisker_right η h
  rw [tensorLeft_mapComp_hom_eqToHom, tensorLeft_mapComp_inv_eqToHom] at e
  exact e

end Gray

end Cattrace.MonoidalBicategory
