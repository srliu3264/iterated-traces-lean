import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# The one-letter demate kit (brick `f2block_right = f2block_left`, G2's R4a; G3 hand UE2, 2026-11-18)

Generic, in any bicategory. For an adjoint pair `(a, a')` with unit `η : 𝟙 ≅ a ≫ a'` and counit `ε : a' ≫ a ≅ 𝟙`:

* `demate_along_injective`: a 2-cell `θ : L ⟶ a' ≫ V` is determined by `a ◁ θ ≫ α⁻¹ ≫ η⁻¹ ▷ V ≫ λ : a ≫ L ⟶ V` (the de-mating along the
  letter `a'` of the target; `whiskerLeft_injective_of_counit` with `ε`, the iso cancelled). Applied three times it de-mates the three
  `a•`-letters `w₁ w₂ w₃` of the brick's target word, one at a time, with the letters' own units and no `compUnit₂` nest.
* `borrow_counit_inv_unit_inv` (the borrow lemma M1 of NOTES.md §5): a letter `a` on the left, the counit inverted creating `a' ≫ a_b`
  right after it, a 2-cell `ζ` consuming the borrowed `a_b`, and the unit inverted closing `a ≫ a'` behind — is `ζ` on the real `a`.
  One `whisker_exchange` and the left triangle inverted (`Cattrace.zigzag_inv_of_left_triangle`, BraidNatMate). The dual of MF's `mate_counit_cancel_left` (PentVarPentagonInvPair), which
  borrows an `a` on the left by a unit and closes by a counit.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section F2BlockKit

variable {C : Type u} [Bicategory.{w, v} C]

/-- **De-mating along one letter is injective.** For `θ₁ θ₂ : L ⟶ a' ≫ V`, if `a ◁ θ₁ ≫ α⁻¹ ≫ η⁻¹ ▷ V ≫ λ = a ◁ θ₂ ≫ α⁻¹ ≫ η⁻¹ ▷ V ≫ λ`
then `θ₁ = θ₂` (`whiskerLeft_injective_of_counit ε` after cancelling the iso). -/
theorem demate_along_injective {X Y Z : C} {a : X ⟶ Y} {a' : Y ⟶ X} (η : 𝟙 X ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 Y)
    {L : Y ⟶ Z} {V : X ⟶ Z} {θ₁ θ₂ : L ⟶ a' ≫ V}
    (h : a ◁ θ₁ ≫ (α_ a a' V).inv ≫ η.inv ▷ V ≫ (λ_ V).hom =
      a ◁ θ₂ ≫ (α_ a a' V).inv ≫ η.inv ▷ V ≫ (λ_ V).hom) :
    θ₁ = θ₂ := by
  apply whiskerLeft_injective_of_counit ε
  exact (cancel_mono ((α_ a a' V).inv ≫ η.inv ▷ V ≫ (λ_ V).hom)).mp h

/-- **The borrow lemma M1**: `a` on the left; `ε⁻¹` creates `a' ≫ a` right after it; `ζ : a ≫ U ⟶ U'` acts on the borrowed `a`
under `a' ◁`; `η⁻¹` closes `a ≫ a'`. The result is `ζ` on the real `a`. -/
theorem borrow_counit_inv_unit_inv {X Y W : C} {a : X ⟶ Y} {a' : Y ⟶ X} (η : 𝟙 X ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 Y)
    (tri : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    {U : Y ⟶ W} {U' : X ⟶ W} (ζ : a ≫ U ⟶ U') :
    a ◁ ((λ_ U).inv ≫ ε.inv ▷ U ≫ (α_ a' a U).hom ≫ a' ◁ ζ) ≫ (α_ a a' U').inv ≫ η.inv ▷ U' ≫ (λ_ U').hom = ζ := by
  have tri' := Cattrace.zigzag_inv_of_left_triangle η ε tri
  calc a ◁ ((λ_ U).inv ≫ ε.inv ▷ U ≫ (α_ a' a U).hom ≫ a' ◁ ζ) ≫ (α_ a a' U').inv ≫ η.inv ▷ U' ≫ (λ_ U').hom
      = 𝟙 (a ≫ U) ⊗≫ a ◁ (ε.inv ▷ U) ⊗≫ ((a ≫ a') ◁ ζ ≫ η.inv ▷ U') ⊗≫ 𝟙 U' := by
        bicategory
    _ = 𝟙 (a ≫ U) ⊗≫ a ◁ (ε.inv ▷ U) ⊗≫ (η.inv ▷ (a ≫ U) ≫ 𝟙 X ◁ ζ) ⊗≫ 𝟙 U' := by
        rw [whisker_exchange]
    _ = 𝟙 (a ≫ U) ⊗≫ (a ◁ ε.inv ≫ (α_ a a' a).inv ≫ η.inv ▷ a) ▷ U ⊗≫ ζ := by
        bicategory
    _ = 𝟙 (a ≫ U) ⊗≫ ((ρ_ a).hom ≫ (λ_ a).inv) ▷ U ⊗≫ ζ := by
        rw [tri']
    _ = ζ := by
        bicategory

/-- **The left triangle transported along an iso `θ : K ≅ Y`**: `(η ≫ θ ▷ K') ▷ Y = Y ◁ (ε⁻¹ ≫ K' ◁ θ)` (the unit of `Y ⊣ K'` whiskered
by `Y` against the inverted counit whiskered by `Y`; with the unitors and the associator). Three `whisker_exchange`s and the left triangle
of `K ⊣ K'`. The identity behind the re-mated `pentVar₁` block: a face `θ` on inputs borrowed by units (letter, then dual) whose outputs
are returned by counits equals the face on inputs borrowed by inverted counits (dual, then letter). -/
theorem left_triangle_transport {X Z : C} {K Y : X ⟶ Z} {K' : Z ⟶ X} (η : 𝟙 X ≅ K ≫ K') (ε : K' ≫ K ≅ 𝟙 Z)
    (tri : η.hom ▷ K ≫ (α_ K K' K).hom ≫ K ◁ ε.hom = (λ_ K).hom ≫ (ρ_ K).inv) (θ : K ≅ Y) :
    (λ_ Y).inv ≫ (η.hom ≫ θ.hom ▷ K') ▷ Y ≫ (α_ Y K' Y).hom = (ρ_ Y).inv ≫ Y ◁ (ε.inv ≫ K' ◁ θ.hom) := by
  have e1 : η.hom ▷ Y = 𝟙 X ◁ θ.inv ≫ η.hom ▷ K ≫ (K ≫ K') ◁ θ.hom := by
    rw [← whisker_exchange η.hom θ.hom, whiskerLeft_inv_hom_assoc]
  have e2 : η.hom ▷ K = (λ_ K).hom ≫ (ρ_ K).inv ≫ K ◁ ε.inv ≫ (α_ K K' K).inv := by
    rw [← cancel_mono (α_ K K' K).hom, ← cancel_mono (K ◁ ε.hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact tri
  calc (λ_ Y).inv ≫ (η.hom ≫ θ.hom ▷ K') ▷ Y ≫ (α_ Y K' Y).hom
      = 𝟙 Y ⊗≫ η.hom ▷ Y ⊗≫ (θ.hom ▷ K') ▷ Y ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by bicategory
    _ = 𝟙 Y ⊗≫ (𝟙 X ◁ θ.inv ≫ η.hom ▷ K ≫ (K ≫ K') ◁ θ.hom) ⊗≫ (θ.hom ▷ K') ▷ Y ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by rw [e1]
    _ = 𝟙 Y ⊗≫ 𝟙 X ◁ θ.inv ⊗≫ ((λ_ K).hom ≫ (ρ_ K).inv ≫ K ◁ ε.inv ≫ (α_ K K' K).inv) ⊗≫
          ((K ≫ K') ◁ θ.hom ≫ (θ.hom ▷ K') ▷ Y) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by rw [e2]; bicategory
    _ = 𝟙 Y ⊗≫ 𝟙 X ◁ θ.inv ⊗≫ K ◁ ε.inv ⊗≫ (K ◁ (K' ◁ θ.hom) ≫ θ.hom ▷ (K' ≫ Y)) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by bicategory
    _ = 𝟙 Y ⊗≫ 𝟙 X ◁ θ.inv ⊗≫ K ◁ ε.inv ⊗≫ (θ.hom ▷ (K' ≫ K) ≫ Y ◁ (K' ◁ θ.hom)) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by
        rw [whisker_exchange θ.hom (K' ◁ θ.hom)]
    _ = 𝟙 Y ⊗≫ 𝟙 X ◁ θ.inv ⊗≫ (K ◁ ε.inv ≫ θ.hom ▷ (K' ≫ K)) ⊗≫ Y ◁ (K' ◁ θ.hom) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by bicategory
    _ = 𝟙 Y ⊗≫ 𝟙 X ◁ θ.inv ⊗≫ (θ.hom ▷ 𝟙 Z ≫ Y ◁ ε.inv) ⊗≫ Y ◁ (K' ◁ θ.hom) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by
        rw [whisker_exchange θ.hom ε.inv]
    _ = 𝟙 Y ⊗≫ (𝟙 X ◁ θ.inv ≫ 𝟙 X ◁ θ.hom) ⊗≫ Y ◁ ε.inv ⊗≫ Y ◁ (K' ◁ θ.hom) ⊗≫ 𝟙 (Y ≫ K' ≫ Y) := by bicategory
    _ = (ρ_ Y).inv ≫ Y ◁ (ε.inv ≫ K' ◁ θ.hom) := by rw [whiskerLeft_inv_hom]; bicategory

/-- **A borrowed pair returned with nothing done to it**: `ε⁻¹` creating `a' ≫ a` in front of `U`, a 2-cell `ζ` on `U` under `(a' ≫ a) ◁`,
and `ε` closing the pair again, is `ζ` (one `whisker_exchange`, `inv_hom_whiskerRight`). -/
theorem cup_cap_cancel {X Y W : C} {a : X ⟶ Y} {a' : Y ⟶ X} (ε : a' ≫ a ≅ 𝟙 Y) {U U' : Y ⟶ W} (ζ : U ⟶ U') :
    (λ_ U).inv ≫ ε.inv ▷ U ≫ (a' ≫ a) ◁ ζ ≫ ε.hom ▷ U' ≫ (λ_ U').hom = ζ := by
  rw [whisker_exchange_assoc ε.hom ζ, inv_hom_whiskerRight_assoc]
  bicategory

end F2BlockKit

end Cattrace.MonoidalBicategory
