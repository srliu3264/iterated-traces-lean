import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Region 6f₅s₂a: two brackets carried behind two slides — the generic exchange on abstract letters, and the gluing of factors

Part module of `Region6f5s2` (`bjRoutes_eq_first_kills`, surgery of block B1 of `lem_cyclic_shift_braiding_syllepsis_compat`; G3 hand GR for G1,
2026-12-02, text protocol). In any bicategory: a word `P · A · X` with a first bracket `κ₁ : X ⟶ X'` behind, a first slide `σ : A ⟶ B · V`
(the block `B` and the letters `V` it leaves behind), a second bracket `κ₂ : V · X' ⟶ Z` on those letters and what the first bracket left, a
second slide `τ : P · B ⟶ B'` on the letters in front and the block. The order `κ₁, σ, κ₂, τ` equals the order `σ, τ, κ₁, κ₂`
(`bjRoutes_double_exchange`): the brackets act behind the block, the slides on the block and in front of it — two `whisker_exchange` and
coherence on abstract letters. The statement is written with plain compositions and explicit associators (no coherence glue), bracketed as
the definitions of `Region6f5s2` cut it (`κ₁ | σ, κ₂ | τ` on the left, `σ, τ | κ₁, κ₂` on the right), so that an instance at composite words is
the statement with the letters substituted, letter for letter. In `Region6f5s2`: `σ` = the slides 3, 4, `τ` = the slides 5, 6 of route FIRST,
`κ₁` = the counit and the kill of `S'×S · S×S'`, `κ₂` = the unit pair removed and the kill of `S'×R' · R'×S'`.
`bjRoutes_glue₃`, `bjRoutes_glue₂`: three (two) factors, each a head, a cell in the context `p ◁ (− ▷ q)` and a tail, with inverse adapter
isomorphisms at the joints, compose to the head, the composite cell in the context, the tail.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Two brackets behind two slides.** For `σ : A ⟶ B ≫ V`, `κ₁ : X ⟶ X'`, `κ₂ : V ≫ X' ⟶ Z`, `τ : P ≫ B ⟶ B'` on the word `P ≫ A ≫ X`: first
`κ₁`, then `σ`, then `κ₂`, then `τ` is first `σ`, then `τ`, then `κ₁`, then `κ₂` (associators written out). Proof: `κ₁` and `σ` act on disjoint
letters (`whisker_exchange σ κ₁`), and so do `τ` and the composite `V ◁ κ₁ ≫ κ₂` (`whisker_exchange τ (V ◁ κ₁ ≫ κ₂)`); coherence between. -/
theorem bjRoutes_double_exchange {a b c d e : C} {P : a ⟶ b} {A : b ⟶ d} {B : b ⟶ c} {V : c ⟶ d} {X X' : d ⟶ e} {Z : c ⟶ e} {B' : a ⟶ c}
    (σ : A ⟶ B ≫ V) (κ₁ : X ⟶ X') (κ₂ : V ≫ X' ⟶ Z) (τ : P ≫ B ⟶ B') :
    P ◁ (A ◁ κ₁) ≫ (P ◁ (σ ▷ X') ≫ P ◁ (α_ B V X').hom ≫ P ◁ (B ◁ κ₂)) ≫ ((α_ P B Z).inv ≫ τ ▷ Z) =
      (P ◁ (σ ▷ X) ≫ P ◁ (α_ B V X).hom ≫ (α_ P B (V ≫ X)).inv ≫ τ ▷ (V ≫ X)) ≫ (B' ◁ (V ◁ κ₁) ≫ B' ◁ κ₂) := by
  calc _ = 𝟙 (P ≫ A ≫ X) ⊗≫ P ◁ (A ◁ κ₁ ≫ σ ▷ X') ⊗≫ P ◁ (B ◁ κ₂) ⊗≫ τ ▷ Z ⊗≫ 𝟙 (B' ≫ Z) := by
        bicategory
    _ = 𝟙 (P ≫ A ≫ X) ⊗≫ P ◁ (σ ▷ X ≫ (B ≫ V) ◁ κ₁) ⊗≫ P ◁ (B ◁ κ₂) ⊗≫ τ ▷ Z ⊗≫ 𝟙 (B' ≫ Z) := by
        rw [whisker_exchange σ κ₁]
    _ = 𝟙 (P ≫ A ≫ X) ⊗≫ P ◁ (σ ▷ X) ⊗≫ ((P ≫ B) ◁ (V ◁ κ₁ ≫ κ₂) ≫ τ ▷ Z) ⊗≫ 𝟙 (B' ≫ Z) := by
        bicategory
    _ = 𝟙 (P ≫ A ≫ X) ⊗≫ P ◁ (σ ▷ X) ⊗≫ (τ ▷ (V ≫ X) ≫ B' ◁ (V ◁ κ₁ ≫ κ₂)) ⊗≫ 𝟙 (B' ≫ Z) := by
        rw [whisker_exchange τ (V ◁ κ₁ ≫ κ₂)]
    _ = _ := by
        bicategory

/-- Three factors glued: `f₁ = h ; p ◁ (x₁ ▷ q) ; j₁`, `f₂ = j₁⁻¹ ; p ◁ (x₂ ▷ q) ; j₂`, `f₃ = j₂⁻¹ ; p ◁ (x₃ ▷ q) ; k` compose to
`h ; p ◁ ((x₁ ; x₂ ; x₃) ▷ q) ; k`. -/
theorem bjRoutes_glue₃ {a b c d : C} {p : a ⟶ b} {q : c ⟶ d} {y₀ y₁ y₂ y₃ : b ⟶ c} {w₀ w₁ w₂ w₃ : a ⟶ d}
    {x₁ : y₀ ⟶ y₁} {x₂ : y₁ ⟶ y₂} {x₃ : y₂ ⟶ y₃} {h : w₀ ⟶ p ≫ y₀ ≫ q} {k : p ≫ y₃ ≫ q ⟶ w₃}
    {j₁ : p ≫ y₁ ≫ q ≅ w₁} {j₂ : p ≫ y₂ ≫ q ≅ w₂} {f₁ : w₀ ⟶ w₁} {f₂ : w₁ ⟶ w₂} {f₃ : w₂ ⟶ w₃}
    (e₁ : f₁ = h ≫ p ◁ (x₁ ▷ q) ≫ j₁.hom) (e₂ : f₂ = j₁.inv ≫ p ◁ (x₂ ▷ q) ≫ j₂.hom) (e₃ : f₃ = j₂.inv ≫ p ◁ (x₃ ▷ q) ≫ k) :
    f₁ ≫ f₂ ≫ f₃ = h ≫ p ◁ ((x₁ ≫ x₂ ≫ x₃) ▷ q) ≫ k := by
  subst e₁ e₂ e₃
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- Two factors glued: `f₁ = h ; p ◁ (x₁ ▷ q) ; j`, `f₂ = j⁻¹ ; p ◁ (x₂ ▷ q) ; k` compose to `h ; p ◁ ((x₁ ; x₂) ▷ q) ; k`. -/
theorem bjRoutes_glue₂ {a b c d : C} {p : a ⟶ b} {q : c ⟶ d} {y₀ y₁ y₂ : b ⟶ c} {w₀ w₁ w₂ : a ⟶ d}
    {x₁ : y₀ ⟶ y₁} {x₂ : y₁ ⟶ y₂} {h : w₀ ⟶ p ≫ y₀ ≫ q} {k : p ≫ y₂ ≫ q ⟶ w₂}
    {j : p ≫ y₁ ≫ q ≅ w₁} {f₁ : w₀ ⟶ w₁} {f₂ : w₁ ⟶ w₂}
    (e₁ : f₁ = h ≫ p ◁ (x₁ ▷ q) ≫ j.hom) (e₂ : f₂ = j.inv ≫ p ◁ (x₂ ▷ q) ≫ k) :
    f₁ ≫ f₂ = h ≫ p ◁ ((x₁ ≫ x₂) ▷ q) ≫ k := by
  subst e₁ e₂
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

end BraidedMonoidalBicategory
end Cattrace
