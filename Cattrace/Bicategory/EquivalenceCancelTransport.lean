import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# Right cancellation along two isomorphic equivalences

Generic brick (G3 hand PX, 2026-12-02; for the stock bridges of Prefix°, Suffix°, instances of DAG node `lem_three_block_cyclic_shift_compat_weak`).
Let `e₁, e₂ : X ⟶ Y` be 1-cells of a bicategory with units `η₁ : 𝟙 X ≅ e₁ ≫ e₁'`, `η₂ : 𝟙 X ≅ e₂ ≫ e₂'`, and let `θ : e₁ ≅ e₂`. If two 2-cells
`Φ₁ : g ≫ e₁ ⟶ h ≫ e₁`, `Φ₂ : g ≫ e₂ ⟶ h ≫ e₂` correspond under `θ` (`Φ₁ ≫ h ◁ θ = g ◁ θ ≫ Φ₂`), their right cancellations
(`Bicategory.rightCancel`, DAG node `lem_whisker_cancel_equivalence`) agree: `Φ₁ / e₁ = Φ₂ / e₂`. Only the left triangle of `e₁` is used
(through the section identity `(Φ₁ / e₁) ▷ e₁ = Φ₁`, `lem_whisker_cancel_equivalence_section`); `e₂` needs no triangle.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {C : Type u} [Bicategory.{w, v} C] {X Y W : C}

/-- **Right cancellations along isomorphic equivalences agree.** `x := Φ₁ / e₁` satisfies `x ▷ e₁ = Φ₁` (`whiskerRight_rightCancel`, the left triangle
of `e₁`); the interchange of `x` with `θ` and the hypothesis give `x ▷ e₂ = Φ₂`; hence `Φ₂ / e₂ = (x ▷ e₂) / e₂ = x` (`rightCancel_whiskerRight`). -/
theorem rightCancel_eq_of_whiskerLeft_comm {e₁ e₂ : X ⟶ Y} {e₁' e₂' : Y ⟶ X}
    (η₁ : 𝟙 X ≅ e₁ ≫ e₁') (ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y) (hLT : leftZigzag η₁.hom ε₁.hom = (λ_ e₁).hom ≫ (ρ_ e₁).inv)
    (η₂ : 𝟙 X ≅ e₂ ≫ e₂') (θ : e₁ ≅ e₂) {g h : W ⟶ X} (Φ₁ : g ≫ e₁ ⟶ h ≫ e₁) (Φ₂ : g ≫ e₂ ⟶ h ≫ e₂)
    (hΦ : Φ₁ ≫ h ◁ θ.hom = g ◁ θ.hom ≫ Φ₂) :
    rightCancel η₁ Φ₁ = rightCancel η₂ Φ₂ := by
  have h₁ := whiskerRight_rightCancel η₁ ε₁ hLT Φ₁
  have ex := whisker_exchange (rightCancel η₁ Φ₁) θ.hom
  have h₂ : rightCancel η₁ Φ₁ ▷ e₂ = Φ₂ := by
    rw [← cancel_epi (g ◁ θ.hom), ex, h₁, hΦ]
  rw [← h₂, rightCancel_whiskerRight]

end CategoryTheory.Bicategory
