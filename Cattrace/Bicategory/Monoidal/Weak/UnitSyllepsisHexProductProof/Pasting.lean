import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The pasting of (HEX), in a bare bicategory (part of `Weak/UnitSyllepsisHexProductProof`)

G3 hand PX, 2026-12-02; for `unitSyllepsisHexProduct` (the proof of G4's proposition `UnitSyllepsisHexProduct X Z`, the de-mated equation of
the unit-syllepsis product; DAG node `lem_unit_syllepsis_breen_product_weak`). Plain bicategory `C`: every 1-cell is a letter, every
2-cell an abstract (iso)morphism, and the three axiom instances of the certificate enter as HYPOTHESES in the shape the landed
statements have; the instances are in the head module. The letters, at the instance (`I` the unit, `b` the braiding, `a`, `a•` the
associator and its inverse): `u = U_I ⊗ b_{X,Z}`, `w = U_I ⊗ b_{Z,X}`, `β₁ = b_{I,Z⊗X}`, `β₂ = b_{Z⊗X,I}`, `β₃ = b_{Z,I⊗X}`, `γ₂ = b_{I⊗X,Z}`,
`c = a_{I,X,Z}`, `a₁ = a_{Z,X,I}`, `a₂ = a_{Z,I,X}`, `a₃ = a_{I,Z,X}` (primes: the inverses), `d₁ = U_Z ⊗ b_{X,I}`, `d₂ = b_{Z,I} ⊗ U_X`,
`e₁ = U_Z ⊗ b_{I,X}`, `e₂ = b_{I,Z} ⊗ U_X`, and Breen's letters `β₀ = b_{I,X⊗Z}`, `x = b_{X,Z} ⊗ U_I`, `p₁ = b_{I,X} ⊗ U_Z`, `p₂ = a_{X,I,Z}`,
`p₃ = U_X ⊗ b_{I,Z}`, `p₄ = a•_{X,Z,I}`, `γ₀ = b_{X⊗I,Z}`.

* `unitHex_var_unit`: the variation `S₁` (both associators of the source moved) is the unit of the first associator followed by the
  variation `S″₁` (one interchange).
* `unitHex_breen_block`: the four cells of (HEX) that are Breen's — the two squares of `b`, `R₁(I,X,Z)`, `S₁(X,I,Z)⁻¹` — are
  `R₁(I,Z,X)`, the counit of `a₁` and `S″₁(I,X,Z)⁻¹` (the Breen axiom solved for them; two interchanges).
* `unitHex_S_side`: `R₁(Z,I,X)⁻¹`, `S″₁(I,X,Z)⁻¹` and the syllepsis `ν₂` of the tensor are the inverse unit of `a₂` followed by the
  syllepses of the strands (the sylleptic axiom against `S` in counit form; the right triangles of `a₂` and of `c`; four interchanges).
* `unitHex_pasting`: (HEX), from the three and the sylleptic axiom against `R` in its `Var₁` form (the right triangle of `a₁`; four
  interchanges).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- `S₁` is the unit of its first associator followed by `S″₁`. -/
theorem unitHex_var_unit {O₂ O₃ O₅ O₆ O₇ O₈ : C}
    {β₂ : O₃ ⟶ O₂} {a₁ : O₃ ⟶ O₅} {a₁' : O₅ ⟶ O₃} {a₃ : O₈ ⟶ O₂} {a₃' : O₂ ⟶ O₈}
    {d₁ : O₅ ⟶ O₆} {a₂' : O₆ ⟶ O₇} {d₂ : O₇ ⟶ O₈}
    (Sz : a₁' ≫ β₂ ≫ a₃' ≅ d₁ ≫ a₂' ≫ d₂) (η₁ : 𝟙 O₃ ≅ a₁ ≫ a₁') (ε₃ : a₃' ≫ a₃ ≅ 𝟙 O₂)
    (S1z : β₂ ≅ a₁ ≫ d₁ ≫ a₂' ≫ d₂ ≫ a₃) (S2z : a₁' ≫ β₂ ≅ d₁ ≫ a₂' ≫ d₂ ≫ a₃)
    (hS1z : S1z.hom = 𝟙 _ ⊗≫ β₂ ◁ ε₃.inv ⊗≫ η₁.hom ▷ (β₂ ≫ a₃' ≫ a₃) ⊗≫ a₁ ◁ Sz.hom ▷ a₃ ⊗≫ 𝟙 _)
    (hS2z : S2z.hom = 𝟙 _ ⊗≫ (a₁' ≫ β₂) ◁ ε₃.inv ⊗≫ Sz.hom ▷ a₃ ⊗≫ 𝟙 _) :
    S1z.hom = 𝟙 _ ⊗≫ η₁.hom ▷ β₂ ⊗≫ a₁ ◁ S2z.hom ⊗≫ 𝟙 _ := by
  rw [hS1z, hS2z]
  calc _ = 𝟙 _ ⊗≫ (𝟙 O₃ ◁ (β₂ ◁ ε₃.inv) ≫ η₁.hom ▷ (β₂ ≫ a₃' ≫ a₃)) ⊗≫ a₁ ◁ Sz.hom ▷ a₃ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ (β₂ ≫ 𝟙 O₂) ≫ (a₁ ≫ a₁') ◁ (β₂ ◁ ε₃.inv)) ⊗≫ a₁ ◁ Sz.hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The Breen block: the two squares of `b`, `R₁(I,X,Z)` and `S₁(X,I,Z)⁻¹` are `R₁(I,Z,X)`, the counit of `a₁` and `S″₁(I,X,Z)⁻¹`. -/
theorem unitHex_breen_block {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ O₁₁ O₁₂ : C}
    {u : O₁ ⟶ O₂} {β₁ : O₂ ⟶ O₃} {c' : O₁ ⟶ O₄} {a₁ : O₃ ⟶ O₅} {a₁' : O₅ ⟶ O₃} {a₂ : O₇ ⟶ O₆} {a₃' : O₂ ⟶ O₈}
    {e₂ : O₈ ⟶ O₇} {e₁ : O₆ ⟶ O₅} {γ₂ : O₄ ⟶ O₆} {β₀ : O₁ ⟶ O₉} {x : O₉ ⟶ O₃} {p₁ : O₄ ⟶ O₁₀} {p₂ : O₁₀ ⟶ O₁₁}
    {p₃ : O₁₁ ⟶ O₁₂} {p₄ : O₁₂ ⟶ O₉} {γ₀ : O₁₀ ⟶ O₅}
    (L1 : β₀ ≅ c' ≫ p₁ ≫ p₂ ≫ p₃ ≫ p₄) (F1 : u ≫ β₁ ≅ β₀ ≫ x) (HR : β₁ ≅ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁')
    (R1 : γ₀ ≫ a₁' ≅ p₂ ≫ p₃ ≫ p₄ ≫ x) (F2 : p₁ ≫ γ₀ ≅ γ₂ ≫ e₁) (HS : c' ≫ γ₂ ≅ u ≫ a₃' ≫ e₂ ≫ a₂)
    (ε₁ : a₁' ≫ a₁ ≅ 𝟙 O₅) (S1x : γ₀ ≅ p₂ ≫ p₃ ≫ p₄ ≫ x ≫ a₁)
    (hS1x : S1x.inv = 𝟙 _ ⊗≫ R1.inv ▷ a₁ ⊗≫ γ₀ ◁ ε₁.hom ⊗≫ 𝟙 _)
    (hBr : 𝟙 (c' ≫ p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ x) ⊗≫ L1.inv ▷ x ⊗≫ F1.inv ⊗≫ u ◁ HR.hom ⊗≫
          𝟙 (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁') =
        𝟙 (c' ≫ p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ x) ⊗≫ c' ◁ p₁ ◁ R1.inv ⊗≫ c' ◁ (F2.hom ▷ a₁') ⊗≫ HS.hom ▷ (e₁ ≫ a₁') ⊗≫
          𝟙 (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁')) :
    (𝟙 _ ⊗≫ F1.hom ▷ a₁ ⊗≫ L1.hom ▷ (x ≫ a₁) ⊗≫ (c' ≫ p₁) ◁ S1x.inv ⊗≫ c' ◁ F2.hom ⊗≫ 𝟙 _ :
        (u ≫ β₁) ≫ a₁ ⟶ c' ≫ γ₂ ≫ e₁) =
      𝟙 _ ⊗≫ u ◁ HR.hom ▷ a₁ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ ε₁.hom ⊗≫ HS.inv ▷ e₁ ⊗≫ 𝟙 _ := by
  have hB' : (𝟙 _ ⊗≫ F1.hom ⊗≫ L1.hom ▷ x ⊗≫ c' ◁ p₁ ◁ R1.inv ⊗≫ c' ◁ (F2.hom ▷ a₁') ⊗≫ 𝟙 _ :
        u ≫ β₁ ⟶ c' ≫ γ₂ ≫ e₁ ≫ a₁') =
      𝟙 _ ⊗≫ u ◁ HR.hom ⊗≫ HS.inv ▷ (e₁ ≫ a₁') ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ F1.hom ⊗≫ L1.hom ▷ x ⊗≫ c' ◁ p₁ ◁ R1.inv ⊗≫ c' ◁ (F2.hom ▷ a₁') ⊗≫
          (HS.hom ▷ (e₁ ≫ a₁') ≫ HS.inv ▷ (e₁ ≫ a₁')) ⊗≫ 𝟙 _ := by
          rw [hom_inv_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ F1.hom ⊗≫ L1.hom ▷ x ⊗≫
          (𝟙 (c' ≫ p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ x) ⊗≫ c' ◁ p₁ ◁ R1.inv ⊗≫ c' ◁ (F2.hom ▷ a₁') ⊗≫ HS.hom ▷ (e₁ ≫ a₁') ⊗≫
            𝟙 (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁')) ⊗≫ HS.inv ▷ (e₁ ≫ a₁') ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ F1.hom ⊗≫ (L1.hom ▷ x ≫ L1.inv ▷ x) ⊗≫ F1.inv ⊗≫ u ◁ HR.hom ⊗≫ HS.inv ▷ (e₁ ≫ a₁') ⊗≫ 𝟙 _ := by
          rw [← hBr]; bicategory
      _ = 𝟙 _ ⊗≫ (F1.hom ≫ F1.inv) ⊗≫ u ◁ HR.hom ⊗≫ HS.inv ▷ (e₁ ≫ a₁') ⊗≫ 𝟙 _ := by
          rw [hom_inv_whiskerRight]; bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]; bicategory
  calc _ = 𝟙 _ ⊗≫ F1.hom ▷ a₁ ⊗≫ L1.hom ▷ (x ≫ a₁) ⊗≫ c' ◁ p₁ ◁ R1.inv ▷ a₁ ⊗≫
        c' ◁ ((p₁ ≫ γ₀) ◁ ε₁.hom ≫ F2.hom ▷ 𝟙 O₅) ⊗≫ 𝟙 _ := by
        rw [hS1x]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ F1.hom ⊗≫ L1.hom ▷ x ⊗≫ c' ◁ p₁ ◁ R1.inv ⊗≫ c' ◁ (F2.hom ▷ a₁') ⊗≫ 𝟙 _ :
          u ≫ β₁ ⟶ c' ≫ γ₂ ≫ e₁ ≫ a₁') ▷ a₁ ⊗≫ (c' ≫ γ₂ ≫ e₁) ◁ ε₁.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ a₁ ⊗≫ (HS.inv ▷ (e₁ ≫ a₁' ≫ a₁) ≫ (c' ≫ γ₂) ◁ (e₁ ◁ ε₁.hom)) ⊗≫ 𝟙 _ := by
        rw [hB']; bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

/-- The S side: `R₁(Z,I,X)⁻¹`, `S″₁(I,X,Z)⁻¹` and the syllepsis of the tensor are the inverse unit of `a₂` and the syllepses of the strands. -/
theorem unitHex_S_side {O₁ O₂ O₄ O₆ O₇ O₈ : C}
    {u : O₁ ⟶ O₂} {a₃' : O₂ ⟶ O₈} {e₂ : O₈ ⟶ O₇} {a₂ : O₇ ⟶ O₆} {a₂' : O₆ ⟶ O₇} {d₂ : O₇ ⟶ O₈} {a₃ : O₈ ⟶ O₂}
    {w : O₂ ⟶ O₁} {c' : O₁ ⟶ O₄} {c : O₄ ⟶ O₁} {γ₂ : O₄ ⟶ O₆} {β₃ : O₆ ⟶ O₄}
    (Sx : c' ≫ γ₂ ≫ a₂' ≅ u ≫ a₃' ≫ e₂) (Rz : a₂ ≫ β₃ ≫ c ≅ d₂ ≫ a₃ ≫ w)
    (η₂ : 𝟙 O₇ ≅ a₂ ≫ a₂') (ε₂ : a₂' ≫ a₂ ≅ 𝟙 O₆)
    (tri₂ : a₂' ◁ η₂.hom ≫ (α_ a₂' a₂ a₂').inv ≫ ε₂.hom ▷ a₂' = (ρ_ a₂').hom ≫ (λ_ a₂').inv)
    (ηc : 𝟙 O₄ ≅ c ≫ c') (εc : c' ≫ c ≅ 𝟙 O₁)
    (tric : c' ◁ ηc.hom ≫ (α_ c' c c').inv ≫ εc.hom ▷ c' = (ρ_ c').hom ≫ (λ_ c').inv)
    (ν₂ : γ₂ ≫ β₃ ≅ 𝟙 O₄) (κ₂ : e₂ ≫ d₂ ≅ 𝟙 O₈) (ε₃ : a₃' ≫ a₃ ≅ 𝟙 O₂) (κ' : u ≫ w ≅ 𝟙 O₁)
    (R1z : β₃ ≅ a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c') (HS : c' ≫ γ₂ ≅ u ≫ a₃' ≫ e₂ ≫ a₂)
    (hR1z : R1z.inv = 𝟙 _ ⊗≫ a₂' ◁ Rz.inv ▷ c' ⊗≫ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫ β₃ ◁ ηc.inv ⊗≫ 𝟙 _)
    (hHS : HS.inv = 𝟙 _ ⊗≫ Sx.inv ▷ a₂ ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ⊗≫ 𝟙 _)
    (hS : (𝟙 _ ⊗≫ Sx.hom ▷ (a₂ ≫ β₃ ≫ c) ⊗≫ (u ≫ a₃' ≫ e₂) ◁ Rz.hom ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫
          u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom : (c' ≫ γ₂ ≫ a₂') ≫ (a₂ ≫ β₃ ≫ c) ⟶ 𝟙 O₁) =
        𝟙 _ ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c) ⊗≫ c' ◁ ν₂.hom ▷ c ⊗≫ εc.hom) :
    (𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂) ◁ R1z.inv ⊗≫ HS.inv ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ :
        u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c' ⟶ c') =
      𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ η₂.inv ▷ (d₂ ≫ a₃ ≫ w ≫ c') ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w ≫ c') ⊗≫
        u ◁ ε₃.hom ▷ (w ≫ c') ⊗≫ κ'.hom ▷ c' ⊗≫ 𝟙 _ := by
  have h2' : a₂' ◁ η₂.inv = (α_ a₂' a₂ a₂').inv ≫ ε₂.hom ▷ a₂' ≫ (λ_ a₂').hom ≫ (ρ_ a₂').inv := by
    rw [← cancel_epi (a₂' ◁ η₂.hom), whiskerLeft_hom_inv, reassoc_of% tri₂]
    simp
  have hc' : εc.hom ▷ c' = (α_ c' c c').hom ≫ c' ◁ ηc.inv ≫ (ρ_ c').hom ≫ (λ_ c').inv := by
    rw [← tric]
    simp
  have hS' : (𝟙 _ ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫ u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom :
        (u ≫ a₃' ≫ e₂) ≫ (d₂ ≫ a₃ ≫ w) ⟶ 𝟙 O₁) =
      𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ Rz.inv ⊗≫ Sx.inv ▷ (a₂ ≫ β₃ ≫ c) ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c) ⊗≫
        c' ◁ ν₂.hom ▷ c ⊗≫ εc.hom := by
    calc _ = 𝟙 _ ⊗≫ ((u ≫ a₃' ≫ e₂) ◁ Rz.inv ≫ (u ≫ a₃' ≫ e₂) ◁ Rz.hom) ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫
          u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom := by
          rw [whiskerLeft_inv_hom]; bicategory
      _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ Rz.inv ⊗≫ (Sx.inv ▷ (a₂ ≫ β₃ ≫ c) ≫ Sx.hom ▷ (a₂ ≫ β₃ ≫ c)) ⊗≫
          (u ≫ a₃' ≫ e₂) ◁ Rz.hom ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫ u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom := by
          rw [inv_hom_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ Rz.inv ⊗≫ Sx.inv ▷ (a₂ ≫ β₃ ≫ c) ⊗≫
          (𝟙 _ ⊗≫ Sx.hom ▷ (a₂ ≫ β₃ ≫ c) ⊗≫ (u ≫ a₃' ≫ e₂) ◁ Rz.hom ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫
            u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom : (c' ≫ γ₂ ≫ a₂') ≫ (a₂ ≫ β₃ ≫ c) ⟶ 𝟙 O₁) := by
          bicategory
      _ = _ := by
          rw [hS]; bicategory
  rw [hR1z, hHS]
  symm
  calc _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ η₂.inv ▷ (d₂ ≫ a₃ ≫ w ≫ c') ⊗≫
        (𝟙 _ ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w) ⊗≫ u ◁ ε₃.hom ▷ w ⊗≫ κ'.hom :
          (u ≫ a₃' ≫ e₂) ≫ (d₂ ≫ a₃ ≫ w) ⟶ 𝟙 O₁) ▷ c' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ (η₂.inv ▷ ((d₂ ≫ a₃ ≫ w) ≫ c') ≫ 𝟙 O₇ ◁ (Rz.inv ▷ c')) ⊗≫
        Sx.inv ▷ (a₂ ≫ β₃ ≫ c ≫ c') ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫ c' ◁ ν₂.hom ▷ (c ≫ c') ⊗≫
        εc.hom ▷ c' ⊗≫ 𝟙 _ := by
        rw [hS']; bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂') ◁ Rz.inv ▷ c' ⊗≫
        ((u ≫ a₃' ≫ e₂) ◁ (η₂.inv ▷ ((a₂ ≫ β₃ ≫ c) ≫ c')) ≫ Sx.inv ▷ (𝟙 O₇ ≫ (a₂ ≫ β₃ ≫ c) ≫ c')) ⊗≫
        (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫ c' ◁ ν₂.hom ▷ (c ≫ c') ⊗≫ εc.hom ▷ c' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂') ◁ Rz.inv ▷ c' ⊗≫ Sx.inv ▷ (a₂ ≫ a₂' ≫ a₂ ≫ β₃ ≫ c ≫ c') ⊗≫
        (c' ≫ γ₂) ◁ (a₂' ◁ η₂.inv) ▷ (a₂ ≫ β₃ ≫ c ≫ c') ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫
        c' ◁ ν₂.hom ▷ (c ≫ c') ⊗≫ (εc.hom ▷ c') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂') ◁ Rz.inv ▷ c' ⊗≫ Sx.inv ▷ (a₂ ≫ a₂' ≫ a₂ ≫ β₃ ≫ c ≫ c') ⊗≫
        (c' ≫ γ₂) ◁ ε₂.hom ▷ (a₂' ≫ a₂ ≫ β₃ ≫ c ≫ c') ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫
        c' ◁ (ν₂.hom ▷ (c ≫ c') ≫ 𝟙 O₄ ◁ ηc.inv) ⊗≫ 𝟙 _ := by
        rw [h2', hc']; bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂') ◁ Rz.inv ▷ c' ⊗≫
        ((𝟙 _ ⊗≫ Sx.inv ▷ a₂ ⊗≫ (c' ≫ γ₂) ◁ ε₂.hom ⊗≫ 𝟙 _ : u ≫ a₃' ≫ e₂ ≫ a₂ ⟶ c' ≫ γ₂) ▷
            (a₂' ≫ a₂ ≫ β₃ ≫ c ≫ c') ≫
          (c' ≫ γ₂) ◁ (𝟙 _ ⊗≫ ε₂.hom ▷ (β₃ ≫ c ≫ c') ⊗≫ β₃ ◁ ηc.inv ⊗≫ 𝟙 _ : a₂' ≫ a₂ ≫ β₃ ≫ c ≫ c' ⟶ β₃)) ⊗≫
        c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

/-- **The pasting of (HEX)**: the two variations, the Breen block `Bk`, the strand syllepsis `κ` and the syllepsis `ν₂` of one tensor
compose to the syllepsis `ν₁` of the other tensor followed by the strand syllepsis `κ'`. -/
theorem unitHex_pasting {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ : C}
    {u : O₁ ⟶ O₂} {β₁ : O₂ ⟶ O₃} {β₂ : O₃ ⟶ O₂} {w : O₂ ⟶ O₁} {c' : O₁ ⟶ O₄}
    {a₁ : O₃ ⟶ O₅} {a₁' : O₅ ⟶ O₃} {d₁ : O₅ ⟶ O₆} {a₂' : O₆ ⟶ O₇} {a₂ : O₇ ⟶ O₆} {d₂ : O₇ ⟶ O₈} {a₃ : O₈ ⟶ O₂}
    {a₃' : O₂ ⟶ O₈} {e₂ : O₈ ⟶ O₇} {e₁ : O₆ ⟶ O₅} {γ₂ : O₄ ⟶ O₆} {β₃ : O₆ ⟶ O₄}
    (S1z : β₂ ≅ a₁ ≫ d₁ ≫ a₂' ≫ d₂ ≫ a₃) (S2z : a₁' ≫ β₂ ≅ d₁ ≫ a₂' ≫ d₂ ≫ a₃)
    (R1z : β₃ ≅ a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c') (HR : β₁ ≅ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁') (HS : c' ≫ γ₂ ≅ u ≫ a₃' ≫ e₂ ≫ a₂)
    (η₁ : 𝟙 O₃ ≅ a₁ ≫ a₁') (ε₁ : a₁' ≫ a₁ ≅ 𝟙 O₅)
    (tri₁ : a₁' ◁ η₁.hom ≫ (α_ a₁' a₁ a₁').inv ≫ ε₁.hom ▷ a₁' = (ρ_ a₁').hom ≫ (λ_ a₁').inv)
    (η₂ : 𝟙 O₇ ≅ a₂ ≫ a₂') (ε₃ : a₃' ≫ a₃ ≅ 𝟙 O₂)
    (κ : e₁ ≫ d₁ ≅ 𝟙 O₆) (κ₂ : e₂ ≫ d₂ ≅ 𝟙 O₈) (κ' : u ≫ w ≅ 𝟙 O₁) (ν₁ : β₁ ≫ β₂ ≅ 𝟙 O₂) (ν₂ : γ₂ ≫ β₃ ≅ 𝟙 O₄)
    (Bk : (u ≫ β₁) ≫ a₁ ⟶ c' ≫ γ₂ ≫ e₁)
    (hS1z : S1z.hom = 𝟙 _ ⊗≫ η₁.hom ▷ β₂ ⊗≫ a₁ ◁ S2z.hom ⊗≫ 𝟙 _)
    (hBk : Bk = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ a₁ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ ε₁.hom ⊗≫ HS.inv ▷ e₁ ⊗≫ 𝟙 _)
    (hSs : (𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂) ◁ R1z.inv ⊗≫ HS.inv ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ :
          u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c' ⟶ c') =
        𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂) ◁ η₂.inv ▷ (d₂ ≫ a₃ ≫ w ≫ c') ⊗≫ (u ≫ a₃') ◁ κ₂.hom ▷ (a₃ ≫ w ≫ c') ⊗≫
          u ◁ ε₃.hom ▷ (w ≫ c') ⊗≫ κ'.hom ▷ c' ⊗≫ 𝟙 _)
    (hRv : (𝟙 _ ⊗≫ (a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ S2z.hom ⊗≫ (a₃' ≫ e₂ ≫ a₂) ◁ (κ.hom ▷ (a₂' ≫ d₂ ≫ a₃)) ⊗≫
          (a₃' ≫ e₂) ◁ (η₂.inv ▷ (d₂ ≫ a₃)) ⊗≫ a₃' ◁ (κ₂.hom ▷ a₃) ⊗≫ ε₃.hom ⊗≫ 𝟙 _ :
          a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁' ≫ β₂ ⟶ 𝟙 O₂) =
        𝟙 _ ⊗≫ HR.inv ▷ β₂ ⊗≫ ν₁.hom ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ (u ≫ β₁) ◁ S1z.hom ▷ (w ≫ c') ⊗≫ (u ≫ β₁ ≫ a₁ ≫ d₁) ◁ R1z.inv ⊗≫ Bk ▷ (d₁ ≫ β₃) ⊗≫
        (c' ≫ γ₂) ◁ κ.hom ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ : u ≫ (β₁ ≫ β₂) ≫ w ≫ c' ⟶ c') =
      𝟙 _ ⊗≫ u ◁ ν₁.hom ▷ (w ≫ c') ⊗≫ κ'.hom ▷ c' ⊗≫ 𝟙 _ := by
  rw [hS1z, hBk]
  calc _ = 𝟙 _ ⊗≫
        ((u ≫ β₁) ◁ (𝟙 _ ⊗≫ η₁.hom ▷ (β₂ ≫ w ≫ c') ⊗≫ a₁ ◁ S2z.hom ▷ (w ≫ c') ⊗≫ (a₁ ≫ d₁) ◁ R1z.inv ⊗≫ 𝟙 _ :
            β₂ ≫ w ≫ c' ⟶ a₁ ≫ d₁ ≫ β₃) ≫
          (u ◁ HR.hom) ▷ (a₁ ≫ d₁ ≫ β₃)) ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ ε₁.hom ▷ (d₁ ≫ β₃) ⊗≫ HS.inv ▷ (e₁ ≫ d₁ ≫ β₃) ⊗≫ (c' ≫ γ₂) ◁ κ.hom ▷ β₃ ⊗≫
        c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁') ◁ η₁.hom ▷ (β₂ ≫ w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁
          ((a₁' ≫ a₁) ◁ (𝟙 _ ⊗≫ S2z.hom ▷ (w ≫ c') ⊗≫ d₁ ◁ R1z.inv ⊗≫ 𝟙 _ : a₁' ≫ β₂ ≫ w ≫ c' ⟶ d₁ ≫ β₃) ≫
            ε₁.hom ▷ (d₁ ≫ β₃)) ⊗≫
        HS.inv ▷ (e₁ ≫ d₁ ≫ β₃) ⊗≫ (c' ≫ γ₂) ◁ κ.hom ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ (a₁' ◁ η₁.hom ≫ (α_ a₁' a₁ a₁').inv ≫ ε₁.hom ▷ a₁') ▷ (β₂ ≫ w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ (𝟙 _ ⊗≫ S2z.hom ▷ (w ≫ c') ⊗≫ d₁ ◁ R1z.inv ⊗≫ 𝟙 _ :
          a₁' ≫ β₂ ≫ w ≫ c' ⟶ d₁ ≫ β₃) ⊗≫
        HS.inv ▷ (e₁ ≫ d₁ ≫ β₃) ⊗≫ (c' ≫ γ₂) ◁ κ.hom ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ S2z.hom ▷ (w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ d₁) ◁ R1z.inv ⊗≫
        (HS.inv ▷ ((e₁ ≫ d₁) ≫ β₃) ≫ (c' ≫ γ₂) ◁ (κ.hom ▷ β₃)) ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        rw [tri₁]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ S2z.hom ▷ (w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂) ◁ ((e₁ ≫ d₁) ◁ R1z.inv ≫ κ.hom ▷ β₃) ⊗≫ HS.inv ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ S2z.hom ▷ (w ≫ c') ⊗≫
        (u ≫ a₃' ≫ e₂ ≫ a₂) ◁ κ.hom ▷ (a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c') ⊗≫
        (𝟙 _ ⊗≫ (u ≫ a₃' ≫ e₂ ≫ a₂) ◁ R1z.inv ⊗≫ HS.inv ▷ β₃ ⊗≫ c' ◁ ν₂.hom ⊗≫ 𝟙 _ :
          u ≫ a₃' ≫ e₂ ≫ a₂ ≫ a₂' ≫ d₂ ≫ a₃ ≫ w ≫ c' ⟶ c') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ HR.hom ▷ (β₂ ≫ w ≫ c') ⊗≫
        u ◁ (𝟙 _ ⊗≫ (a₃' ≫ e₂ ≫ a₂ ≫ e₁) ◁ S2z.hom ⊗≫ (a₃' ≫ e₂ ≫ a₂) ◁ (κ.hom ▷ (a₂' ≫ d₂ ≫ a₃)) ⊗≫
          (a₃' ≫ e₂) ◁ (η₂.inv ▷ (d₂ ≫ a₃)) ⊗≫ a₃' ◁ (κ₂.hom ▷ a₃) ⊗≫ ε₃.hom ⊗≫ 𝟙 _ :
          a₃' ≫ e₂ ≫ a₂ ≫ e₁ ≫ a₁' ≫ β₂ ⟶ 𝟙 O₂) ▷ (w ≫ c') ⊗≫ κ'.hom ▷ c' ⊗≫ 𝟙 _ := by
        rw [hSs]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ (HR.hom ▷ β₂ ≫ HR.inv ▷ β₂) ▷ (w ≫ c') ⊗≫ u ◁ ν₁.hom ▷ (w ≫ c') ⊗≫ κ'.hom ▷ c' ⊗≫ 𝟙 _ := by
        rw [hRv]; bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]; bicategory

end BraidedMonoidalBicategory

end Cattrace
