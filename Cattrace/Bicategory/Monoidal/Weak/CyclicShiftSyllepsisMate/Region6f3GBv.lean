import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6f₃GBv: two frame identities of an adjoint equivalence, for brick GB

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB). Generic, in a bicategory, for
`e ⊣ e'` with unit `η : 𝟙 ≅ e ≫ e'`, counit `ε : e' ≫ e ≅ 𝟙` and the right triangle in the form `ε⁻¹ ▷ e' ; α ; e' ◁ η⁻¹ = λ ; ρ⁻¹`
(`whiskerLeftEquiv_assocInv_left_triangle`, `whiskerRightEquiv_assocInv_left_triangle` give it for the whiskered associators).

* `whiskerLeft_iso_eq_counit_conj` (GB-head): a cell `θ : 𝟙 ≅ Y₁ ≫ Y₂ ≫ e'` whiskered by `e'` on the left is the counit inserted, `θ` under `e'`
  between the two letters of the counit, the counit again — the frame letter `e'` in front of `θ`'s target is the one the counit creates;
* `counit_whiskerRight_iso_eq` (GB-tail): the counit on `e' ≫ e` followed by a cell `ψ : X ≅ e' ≫ Z` is `ψ` under `e' ≫ e` followed by the unit
  inverted on `e ≫ e'` — the frame letter `e'` in front of `ψ`'s target is the one the counit would have eaten.
-/

universe w v u
open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- The right triangle, read as `ε⁻¹ ▷ e' = λ ; ρ⁻¹ ; e' ◁ η ; α⁻¹`. -/
theorem counit_inv_whiskerRight_of_triangle {A A' : C} {e : A ⟶ A'} {e' : A' ⟶ A} (η : 𝟙 A ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 A')
    (hT : ε.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η.inv = (λ_ e').hom ≫ (ρ_ e').inv) :
    ε.inv ▷ e' = (λ_ e').hom ≫ (ρ_ e').inv ≫ e' ◁ η.hom ≫ (α_ e' e e').inv := by
  rw [← reassoc_of% hT]; simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The right triangle, read as `ε ▷ e' = α ; e' ◁ η⁻¹ ; ρ ; λ⁻¹`. -/
theorem counit_hom_whiskerRight_of_triangle {A A' : C} {e : A ⟶ A'} {e' : A' ⟶ A} (η : 𝟙 A ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 A')
    (hT : ε.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η.inv = (λ_ e').hom ≫ (ρ_ e').inv) :
    ε.hom ▷ e' = (α_ e' e e').hom ≫ e' ◁ η.inv ≫ (ρ_ e').hom ≫ (λ_ e').inv := by
  rw [← cancel_epi (ε.inv ▷ e'), inv_hom_whiskerRight, reassoc_of% hT]
  simp

/-- **(GB-head)** `e' ◁ θ = ε⁻¹ ▷ e' ⊗≫ (e' ◁ θ) ▷ e ▷ e' ⊗≫ (e' ≫ Y₁ ≫ Y₂) ◁ ε ▷ e'`. -/
theorem whiskerLeft_iso_eq_counit_conj {A A' P : C} {e : A ⟶ A'} {e' : A' ⟶ A} (η : 𝟙 A ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 A')
    (hT : ε.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η.inv = (λ_ e').hom ≫ (ρ_ e').inv)
    {Y₁ : A ⟶ P} {Y₂ : P ⟶ A'} (θ : 𝟙 A ≅ Y₁ ≫ Y₂ ≫ e') :
    e' ◁ θ.hom =
      𝟙 (e' ≫ 𝟙 A) ⊗≫ ε.inv ▷ e' ⊗≫ (e' ◁ θ.hom) ▷ e ▷ e' ⊗≫ (e' ≫ Y₁ ≫ Y₂) ◁ ε.hom ▷ e' ⊗≫ 𝟙 (e' ≫ Y₁ ≫ Y₂ ≫ e') := by
  have h2 : e' ◁ η.hom ≫ (α_ e' e e').inv ≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv := by
    rw [counit_hom_whiskerRight_of_triangle η ε hT]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  symm
  calc _ = 𝟙 (e' ≫ 𝟙 A) ⊗≫ e' ◁ ((λ_ (𝟙 A)).inv ≫ 𝟙 A ◁ η.hom ≫ θ.hom ▷ (e ≫ e')) ⊗≫
        e' ◁ ((Y₁ ≫ Y₂) ◁ ((α_ e' e e').inv ≫ ε.hom ▷ e')) ⊗≫ 𝟙 (e' ≫ Y₁ ≫ Y₂ ≫ e') := by
          rw [counit_inv_whiskerRight_of_triangle η ε hT]
          bicategory
    _ = 𝟙 (e' ≫ 𝟙 A) ⊗≫ e' ◁ ((λ_ (𝟙 A)).inv ≫ θ.hom ▷ 𝟙 A ≫ (Y₁ ≫ Y₂ ≫ e') ◁ η.hom) ⊗≫
        e' ◁ ((Y₁ ≫ Y₂) ◁ ((α_ e' e e').inv ≫ ε.hom ▷ e')) ⊗≫ 𝟙 (e' ≫ Y₁ ≫ Y₂ ≫ e') := by
          rw [whisker_exchange]
    _ = 𝟙 (e' ≫ 𝟙 A) ⊗≫ e' ◁ θ.hom ⊗≫
        e' ◁ ((Y₁ ≫ Y₂) ◁ (e' ◁ η.hom ≫ (α_ e' e e').inv ≫ ε.hom ▷ e')) ⊗≫ 𝟙 (e' ≫ Y₁ ≫ Y₂ ≫ e') := by
          bicategory
    _ = _ := by
          rw [h2]
          bicategory

/-- **(GB-tail)** `ε ▷ X ⊗≫ ψ = (e' ≫ e) ◁ ψ ⊗≫ e' ◁ (η⁻¹ ▷ Z)`. -/
theorem counit_whiskerRight_iso_eq {A A' Q : C} {e : A ⟶ A'} {e' : A' ⟶ A} (η : 𝟙 A ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 A')
    (hT : ε.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η.inv = (λ_ e').hom ≫ (ρ_ e').inv)
    {X : A' ⟶ Q} {Z : A ⟶ Q} (ψ : X ≅ e' ≫ Z) :
    ε.hom ▷ X ⊗≫ ψ.hom = (e' ≫ e) ◁ ψ.hom ⊗≫ e' ◁ (η.inv ▷ Z) ⊗≫ 𝟙 (e' ≫ Z) := by
  calc _ = 𝟙 ((e' ≫ e) ≫ X) ⊗≫ (ε.hom ▷ X ≫ 𝟙 A' ◁ ψ.hom) ⊗≫ 𝟙 (e' ≫ Z) := by
          bicategory
    _ = 𝟙 ((e' ≫ e) ≫ X) ⊗≫ ((e' ≫ e) ◁ ψ.hom ≫ ε.hom ▷ (e' ≫ Z)) ⊗≫ 𝟙 (e' ≫ Z) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((e' ≫ e) ≫ X) ⊗≫ (e' ≫ e) ◁ ψ.hom ⊗≫ (ε.hom ▷ e') ▷ Z ⊗≫ 𝟙 (e' ≫ Z) := by
          bicategory
    _ = _ := by
          rw [counit_hom_whiskerRight_of_triangle η ε hT]
          bicategory

end Cattrace.BraidedMonoidalBicategory
