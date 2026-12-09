import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: assembly, stage II (the two pentagon pairs behind the units)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/AssemblyPairs` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The cells of `rebracketPostB` and `swapsResidueLinkRightMid` that carry the pairs `π(Z',Bz,Bx,Y)` and `π(Ez,X',Bx,Y)` are interleaved with the
naturality cell `Nat₅` of `a` at `(U_{Ez}, a•_{X',X,Y'}, U_Y)` and the tensorator `m₇'` of `rebracketPostB`. On abstract cells of a plain
bicategory (`Bl₁` = the two units, `pentRev`, the naturality cell of `a•`; `V₂i` = `pentVar₂⁻¹`; `Bl₂` = `pentVar₁⁻¹`, the naturality cell of
`a`, `π⁻¹`):

* `back_mid_pairs_reorder`: `Nat₅` passes in front and `m₇'` behind (two interchanges); the pair cells then stand together and are the unit
  `W₁` (`hP`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {O₀ O₄ O₅ O₇ O₁₂ O₁₃ O₁₄ O₁₆ O₁₇ O₁₈ : C}

/-- Stage II of the assembly (module docstring). -/
theorem back_mid_pairs_reorder {y₂ : O₀ ⟶ O₁₂} {y₃ : O₁₂ ⟶ O₁₃} {y₄ : O₁₃ ⟶ O₁₄} {y₅ : O₁₄ ⟶ O₄} {x₅ : O₄ ⟶ O₅} {g₃' : O₅ ⟶ O₇}
    {p : O₀ ⟶ O₁₆} {aT' : O₁₆ ⟶ O₁₃} {z : O₁₄ ⟶ O₁₇} {gk : O₁₇ ⟶ O₅} {v₂ : O₁₆ ⟶ O₁₈} {g₁' : O₁₈ ⟶ O₁₇} {g₁ : O₁₇ ⟶ O₁₈}
    {gφ : O₁₈ ⟶ O₇}
    (Bl₁ : y₂ ≫ y₃ ⟶ p ≫ aT') (V₂i : aT' ≫ y₄ ≫ z ⟶ v₂ ≫ g₁') (Bl₂ : p ≫ v₂ ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁)
    (Nat₅ : y₅ ≫ x₅ ⟶ z ≫ gk) (m₇' : g₁' ≫ gk ≫ g₃' ⟶ gφ) (W₁ : 𝟙 O₁₇ ⟶ g₁ ≫ g₁')
    (hP : (𝟙 _ ⊗≫ Bl₁ ▷ (y₄ ≫ z) ⊗≫ p ◁ V₂i ⊗≫ Bl₂ ▷ g₁' ⊗≫ 𝟙 _ : y₂ ≫ y₃ ≫ y₄ ≫ z ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') =
      𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ Bl₁ ▷ (y₄ ≫ y₅ ≫ x₅ ≫ g₃') ⊗≫ (p ≫ aT' ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ p ◁ (V₂i ▷ (gk ≫ g₃')) ⊗≫ (p ≫ v₂) ◁ m₇' ⊗≫
        Bl₂ ▷ gφ ⊗≫ 𝟙 _ : y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ x₅ ≫ g₃' ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ gφ) =
      𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z) ◁ (W₁ ▷ (gk ≫ g₃')) ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ◁ m₇' ⊗≫
        𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (Bl₁ ▷ (y₄ ≫ (y₅ ≫ x₅) ≫ g₃') ≫ (p ≫ aT') ◁ (y₄ ◁ (Nat₅ ▷ g₃'))) ⊗≫ p ◁ (V₂i ▷ (gk ≫ g₃')) ⊗≫
          (p ≫ v₂) ◁ m₇' ⊗≫ Bl₂ ▷ gφ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((y₂ ≫ y₃) ◁ (y₄ ◁ (Nat₅ ▷ g₃')) ≫ Bl₁ ▷ (y₄ ≫ (z ≫ gk) ≫ g₃')) ⊗≫ p ◁ (V₂i ▷ (gk ≫ g₃')) ⊗≫
          (p ≫ v₂) ◁ m₇' ⊗≫ Bl₂ ▷ gφ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ Bl₁ ▷ (y₄ ≫ z ≫ gk ≫ g₃') ⊗≫ p ◁ (V₂i ▷ (gk ≫ g₃')) ⊗≫
          ((p ≫ v₂) ◁ m₇' ≫ Bl₂ ▷ gφ) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ Bl₁ ▷ (y₄ ≫ z ≫ gk ≫ g₃') ⊗≫ p ◁ (V₂i ▷ (gk ≫ g₃')) ⊗≫
          (Bl₂ ▷ (g₁' ≫ gk ≫ g₃') ≫ (y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ◁ m₇') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫
          (𝟙 _ ⊗≫ Bl₁ ▷ (y₄ ≫ z) ⊗≫ p ◁ V₂i ⊗≫ Bl₂ ▷ g₁' ⊗≫ 𝟙 _ : y₂ ≫ y₃ ≫ y₄ ≫ z ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') ▷
            (gk ≫ g₃') ⊗≫
          (y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ◁ m₇' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hP]; bicategory

/-- The hypothesis `hP` of `back_mid_pairs_reorder` from the two pairs: `H2` (the units `U₀`, `pentRev = R`, `pentVar₁⁻¹ = V₁i` are the unit `η₂`)
and `H3` (`η₂`, the naturality cell `b₄`, `pentVar₂⁻¹ = V₂i`, the naturality cell `m₂₃`, `π⁻¹ = π₃i` are the unit `W₁`); `V₁i` passes in front
of `b₄ ; V₂i` (one interchange). -/
theorem back_mid_pairs_units {O₉ O₁₁ O₁₅ : C} {y₂ : O₀ ⟶ O₁₂} {y₃ : O₁₂ ⟶ O₁₃} {y₄ : O₁₃ ⟶ O₁₄} {z : O₁₄ ⟶ O₁₇}
    {a : O₀ ⟶ O₉} {b : O₉ ⟶ O₁₁} {b' : O₁₁ ⟶ O₉} {a' : O₉ ⟶ O₀} {r₁ : O₁₁ ⟶ O₁₅} {r₂ : O₁₅ ⟶ O₁₂} {aS₂ : O₁₂ ⟶ O₁₅}
    {k₁' : O₁₅ ⟶ O₁₆} {aT' : O₁₆ ⟶ O₁₃} {aT : O₁₃ ⟶ O₁₆} {v₂ : O₁₆ ⟶ O₁₈} {g₁' : O₁₈ ⟶ O₁₇} {g₁ : O₁₇ ⟶ O₁₈}
    (U₀ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') (R : b' ≫ a' ≫ y₂ ⟶ r₁ ≫ r₂) (V₁i : a ≫ b ≫ r₁ ⟶ y₂ ≫ aS₂) (η₂ : 𝟙 O₁₂ ⟶ aS₂ ≫ r₂)
    (b₄ : r₂ ≫ y₃ ⟶ k₁' ≫ aT') (V₂i : aT' ≫ y₄ ≫ z ⟶ v₂ ≫ g₁') (m₂₃ : aS₂ ≫ k₁' ⟶ y₃ ≫ aT) (π₃i : aT ≫ v₂ ⟶ y₄ ≫ z ≫ g₁)
    (W₁ : 𝟙 O₁₇ ⟶ g₁ ≫ g₁')
    (H2 : (𝟙 _ ⊗≫ U₀ ▷ y₂ ⊗≫ (a ≫ b) ◁ R ⊗≫ V₁i ▷ r₂ ⊗≫ 𝟙 _ : y₂ ⟶ y₂ ≫ aS₂ ≫ r₂) = 𝟙 _ ⊗≫ y₂ ◁ η₂ ⊗≫ 𝟙 _)
    (H3 : (𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (b₄ ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₁') ◁ V₂i ⊗≫ m₂₃ ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫
        𝟙 _ : y₃ ≫ y₄ ≫ z ⟶ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') = 𝟙 _ ⊗≫ (y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫
        (𝟙 _ ⊗≫ U₀ ▷ (y₂ ≫ y₃) ⊗≫ (a ≫ b) ◁ (R ▷ y₃) ⊗≫ (a ≫ b ≫ r₁) ◁ b₄ ⊗≫ 𝟙 _ : y₂ ≫ y₃ ⟶ (a ≫ b ≫ r₁ ≫ k₁') ≫ aT') ▷
          (y₄ ≫ z) ⊗≫
        (a ≫ b ≫ r₁ ≫ k₁') ◁ V₂i ⊗≫
        (𝟙 _ ⊗≫ V₁i ▷ (k₁' ≫ v₂) ⊗≫ y₂ ◁ (m₂₃ ▷ v₂) ⊗≫ (y₂ ≫ y₃) ◁ π₃i ⊗≫ 𝟙 _ :
          (a ≫ b ≫ r₁ ≫ k₁') ≫ v₂ ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ▷ g₁' ⊗≫ 𝟙 _ :
      y₂ ≫ y₃ ≫ y₄ ≫ z ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') = 𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ U₀ ▷ (y₂ ≫ y₃ ≫ y₄ ≫ z) ⊗≫ (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ z)) ⊗≫
          ((a ≫ b ≫ r₁) ◁ (𝟙 _ ⊗≫ b₄ ▷ (y₄ ≫ z) ⊗≫ k₁' ◁ V₂i ⊗≫ 𝟙 _ : r₂ ≫ y₃ ≫ y₄ ≫ z ⟶ k₁' ≫ v₂ ≫ g₁') ≫
            V₁i ▷ (k₁' ≫ v₂ ≫ g₁')) ⊗≫
          y₂ ◁ (m₂₃ ▷ (v₂ ≫ g₁')) ⊗≫ (y₂ ≫ y₃) ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ U₀ ▷ (y₂ ≫ y₃ ≫ y₄ ≫ z) ⊗≫ (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ z)) ⊗≫
          (V₁i ▷ (r₂ ≫ y₃ ≫ y₄ ≫ z) ≫
            (y₂ ≫ aS₂) ◁ (𝟙 _ ⊗≫ b₄ ▷ (y₄ ≫ z) ⊗≫ k₁' ◁ V₂i ⊗≫ 𝟙 _ : r₂ ≫ y₃ ≫ y₄ ≫ z ⟶ k₁' ≫ v₂ ≫ g₁')) ⊗≫
          y₂ ◁ (m₂₃ ▷ (v₂ ≫ g₁')) ⊗≫ (y₂ ≫ y₃) ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ U₀ ▷ y₂ ⊗≫ (a ≫ b) ◁ R ⊗≫ V₁i ▷ r₂ ⊗≫ 𝟙 _ : y₂ ⟶ y₂ ≫ aS₂ ≫ r₂) ▷ (y₃ ≫ y₄ ≫ z) ⊗≫
          y₂ ◁ (aS₂ ◁ (b₄ ▷ (y₄ ≫ z))) ⊗≫ y₂ ◁ ((aS₂ ≫ k₁') ◁ V₂i) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ g₁')) ⊗≫
          (y₂ ≫ y₃) ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ y₂ ◁ η₂ ⊗≫ 𝟙 _ : y₂ ⟶ y₂ ≫ aS₂ ≫ r₂) ▷ (y₃ ≫ y₄ ≫ z) ⊗≫
          y₂ ◁ (aS₂ ◁ (b₄ ▷ (y₄ ≫ z))) ⊗≫ y₂ ◁ ((aS₂ ≫ k₁') ◁ V₂i) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ g₁')) ⊗≫
          (y₂ ≫ y₃) ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        rw [H2]
    _ = 𝟙 _ ⊗≫
          y₂ ◁ (𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (b₄ ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₁') ◁ V₂i ⊗≫ m₂₃ ▷ (v₂ ≫ g₁') ⊗≫
            y₃ ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ : y₃ ≫ y₄ ≫ z ⟶ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [H3]; bicategory

end Generic

end Cattrace.MonoidalBicategory
