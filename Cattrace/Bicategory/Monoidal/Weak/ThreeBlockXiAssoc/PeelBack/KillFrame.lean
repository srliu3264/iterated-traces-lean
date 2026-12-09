import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Junction PEEL-BACK of brick TΞ, part `KillFrame`: the frame of the square (x5) on abstract letters

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
In ANY bicategory: a word `a₁ ⊙ n ⊙ q ⊙ t` whose pair `n ⊙ q` is closed by a cell `κ : n ⊙ q ⟶ 𝟙`, the letter `a₁` opened by `Φ : a₁ ⟶ P' ⊙ j'`,
and a pair inserted by `ζ : 𝟙 ⟶ e ⊙ e'` in front of `j'`. On the other route the two letters `n`, `q` are first carried through `j'`
(`ψ₁ : j' ⊙ n ≅ k ⊙ j`, `ψ₂ : j ⊙ q ≅ k₂ ⊙ j'`) and their images closed by `κ' : k ⊙ k₂ ⟶ 𝟙`. If closing behind `j'` is carrying both letters
through `j'` and closing in front (`XiPeelKillCore`: `κ' ▷ j' = k ◁ ψ₂⁻¹ ≫ ψ₁⁻¹ ▷ q ≫ j' ◁ κ`), the two routes agree. Proof: two interchanges
(`whisker_exchange`: `κ'` past `ζ`, `κ` past `Φ`), `ψ ≫ ψ⁻¹ = 𝟙` twice, and the hypothesis. The letters are variables, so every coherence step
is on a short word.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

/-- The hypothesis of `xiPeel_kill_frame` (on the window `k ⊙ k₂ ⊙ j'`): closing the carried pair in front of `j'` is un-carrying both letters
and closing the pair behind `j'`. -/
def XiPeelKillCore {C : Type u₁} [Bicategory.{w₁, v₁} C] {o₁ o₂ o₃ o₄ : C}
    {n : o₁ ⟶ o₂} {q : o₂ ⟶ o₁} {j' : o₃ ⟶ o₁} {j : o₄ ⟶ o₂} {k : o₃ ⟶ o₄} {k₂ : o₄ ⟶ o₃}
    (κ : n ≫ q ⟶ 𝟙 o₁) (ψ₁ : j' ≫ n ≅ k ≫ j) (ψ₂ : j ≫ q ≅ k₂ ≫ j') (κ' : k ≫ k₂ ⟶ 𝟙 o₃) : Prop :=
  𝟙 (k ≫ k₂ ≫ j') ⊗≫ κ' ▷ j' ⊗≫ 𝟙 j' = 𝟙 _ ⊗≫ k ◁ ψ₂.inv ⊗≫ ψ₁.inv ▷ q ⊗≫ j' ◁ κ ⊗≫ 𝟙 j'

/-- **Frame of the square (x5) of the junctions of brick TΞ, on abstract letters** (see the module docstring). -/
theorem xiPeel_kill_frame {C : Type u₁} [Bicategory.{w₁, v₁} C] {o₀ o₁ o₂ o₃ o₄ o₆ o₉ : C}
    {a₁ : o₀ ⟶ o₁} {n : o₁ ⟶ o₂} {q : o₂ ⟶ o₁} {t : o₁ ⟶ o₉} {P' : o₀ ⟶ o₃} {j' : o₃ ⟶ o₁} {j : o₄ ⟶ o₂} {k : o₃ ⟶ o₄} {k₂ : o₄ ⟶ o₃}
    {e : o₃ ⟶ o₆} {e' : o₆ ⟶ o₃}
    (Φ : a₁ ⟶ P' ≫ j') (κ : n ≫ q ⟶ 𝟙 o₁) (ψ₁ : j' ≫ n ≅ k ≫ j) (ψ₂ : j ≫ q ≅ k₂ ≫ j') (ζ : 𝟙 o₃ ⟶ e ≫ e') (κ' : k ≫ k₂ ⟶ 𝟙 o₃)
    (hcore : XiPeelKillCore κ ψ₁ ψ₂ κ') :
    a₁ ◁ κ ▷ t ≫ (𝟙 _ ⊗≫ Φ ▷ t ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t)) =
      𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ ψ₁.hom ▷ (q ≫ t) ⊗≫ (P' ≫ k) ◁ ψ₂.hom ▷ t ⊗≫ (P' ≫ k ≫ k₂) ◁ ζ ▷ (j' ≫ t) ⊗≫
        P' ◁ κ' ▷ (e ≫ e' ≫ j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by
  have h : 𝟙 (k ≫ k₂ ≫ j') ⊗≫ κ' ▷ j' ⊗≫ 𝟙 j' = 𝟙 _ ⊗≫ k ◁ ψ₂.inv ⊗≫ ψ₁.inv ▷ q ⊗≫ j' ◁ κ ⊗≫ 𝟙 j' := hcore
  have exA := whisker_exchange κ' (ζ ▷ (j' ≫ t))
  have exB := whisker_exchange Φ (κ ▷ t)
  symm
  calc
    𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ ψ₁.hom ▷ (q ≫ t) ⊗≫ (P' ≫ k) ◁ ψ₂.hom ▷ t ⊗≫ (P' ≫ k ≫ k₂) ◁ ζ ▷ (j' ≫ t) ⊗≫
        P' ◁ κ' ▷ (e ≫ e' ≫ j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t)
        = 𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ ψ₁.hom ▷ (q ≫ t) ⊗≫ (P' ≫ k) ◁ ψ₂.hom ▷ t ⊗≫
            P' ◁ ((k ≫ k₂) ◁ (ζ ▷ (j' ≫ t)) ≫ κ' ▷ ((e ≫ e') ≫ (j' ≫ t))) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by bicategory
    _ = 𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ ψ₁.hom ▷ (q ≫ t) ⊗≫ (P' ≫ k) ◁ ψ₂.hom ▷ t ⊗≫
          P' ◁ (𝟙 (k ≫ k₂ ≫ j') ⊗≫ κ' ▷ j' ⊗≫ 𝟙 j') ▷ t ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by
      rw [exA]; bicategory
    _ = 𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ ψ₁.hom ▷ (q ≫ t) ⊗≫ (P' ≫ k) ◁ (ψ₂.hom ≫ ψ₂.inv) ▷ t ⊗≫ P' ◁ ψ₁.inv ▷ (q ≫ t) ⊗≫
          (P' ≫ j') ◁ κ ▷ t ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ Φ ▷ (n ≫ q ≫ t) ⊗≫ P' ◁ (ψ₁.hom ≫ ψ₁.inv) ▷ (q ≫ t) ⊗≫ (P' ≫ j') ◁ κ ▷ t ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫
          𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (Φ ▷ ((n ≫ q) ≫ t) ≫ (P' ≫ j') ◁ (κ ▷ t)) ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = a₁ ◁ κ ▷ t ≫ (𝟙 _ ⊗≫ Φ ▷ t ⊗≫ P' ◁ ζ ▷ (j' ≫ t) ⊗≫ 𝟙 (P' ≫ e ≫ e' ≫ j' ≫ t)) := by
      rw [← exB]; bicategory

end Cattrace
