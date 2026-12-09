import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: assembly, stage III (the normal form)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/AssemblyNormal` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

After stages I and II the left chain is: the unit `W` (of `U_{Ez} ⊗ a_{Ex,Y',Y}`), the cell `XE` (`chiSimp` under `− ⊗ U_Y`, then
`cancelInner`), the cell `PP` (= `Nat₅`, the unit `W₁`, the tensorator `m₇'`, by stage II: `hPP`) and `Q` (`pentagonCell Z' Z X' Bx` under
`− ⊗ U_Y`). On abstract cells of a plain bicategory:

* `back_mid_normal_form`: `Q` and `W` pass the cells between them (four interchanges); the chain is `NF₁ = XE ; Q` (`h4`: the mid-strand
  cell under `− ⊗ U_Y`), `Nat₅`, and `NF₃ = W₁ ; W ; m₇'` (`h5`: the two units under `U_{Ez} ⊗ −`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {O₀ O₄ O₅ O₇ O₁₄ O₁₇ O₁₈ : C}

/-- Stage III of the assembly (module docstring). -/
theorem back_mid_normal_form {s₀ : O₀ ⟶ O₄} {e : O₄ ⟶ O₅} {g₃' : O₅ ⟶ O₇} {g₃ : O₇ ⟶ O₅} {yy : O₀ ⟶ O₁₄} {y₅ : O₁₄ ⟶ O₄}
    {ζ : O₀ ⟶ O₁₄} {z : O₁₄ ⟶ O₁₇} {gk : O₁₇ ⟶ O₅} {g₁ : O₁₇ ⟶ O₁₈} {g₁' : O₁₈ ⟶ O₁₇} {gφ : O₁₈ ⟶ O₇}
    (XE : s₀ ⟶ yy ≫ y₅) (W : 𝟙 O₅ ⟶ g₃' ≫ g₃) (PP : yy ≫ y₅ ≫ e ≫ g₃' ⟶ yy ≫ z ≫ g₁ ≫ gφ) (Q : yy ⟶ ζ)
    (Nat₅ : y₅ ≫ e ⟶ z ≫ gk) (W₁ : 𝟙 O₁₇ ⟶ g₁ ≫ g₁') (m₇' : g₁' ≫ gk ≫ g₃' ⟶ gφ) (NF₁ : s₀ ⟶ ζ ≫ y₅)
    (NF₃ : gk ⟶ g₁ ≫ gφ ≫ g₃)
    (hPP : PP = 𝟙 _ ⊗≫ yy ◁ (Nat₅ ▷ g₃') ⊗≫ (yy ≫ z) ◁ (W₁ ▷ (gk ≫ g₃')) ⊗≫ (yy ≫ z ≫ g₁) ◁ m₇' ⊗≫ 𝟙 _)
    (h4 : NF₁ = 𝟙 _ ⊗≫ XE ⊗≫ Q ▷ y₅ ⊗≫ 𝟙 _)
    (h5 : NF₃ = 𝟙 _ ⊗≫ W₁ ▷ gk ⊗≫ (g₁ ≫ g₁' ≫ gk) ◁ W ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ (s₀ ≫ e) ◁ W ⊗≫ XE ▷ (e ≫ g₃' ≫ g₃) ⊗≫ PP ▷ g₃ ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ :
      s₀ ≫ e ⟶ ζ ≫ z ≫ g₁ ≫ gφ ≫ g₃) =
      𝟙 _ ⊗≫ NF₁ ▷ e ⊗≫ ζ ◁ Nat₅ ⊗≫ (ζ ≫ z) ◁ NF₃ ⊗≫ 𝟙 _ := by
  subst hPP h4 h5
  have hW : (𝟙 _ ⊗≫ gk ◁ W ⊗≫ W₁ ▷ (gk ≫ g₃' ≫ g₃) ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ : gk ⟶ g₁ ≫ gφ ≫ g₃) =
      𝟙 _ ⊗≫ W₁ ▷ gk ⊗≫ (g₁ ≫ g₁' ≫ gk) ◁ W ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (gk ◁ W) ≫ W₁ ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (W₁ ▷ (gk ≫ 𝟙 _) ≫ (g₁ ≫ g₁') ◁ (gk ◁ W)) ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  calc _ = 𝟙 _ ⊗≫
          ((s₀ ≫ e) ◁ W ≫ (𝟙 _ ⊗≫ XE ▷ e ⊗≫ yy ◁ Nat₅ ⊗≫ 𝟙 _ : s₀ ≫ e ⟶ yy ≫ z ≫ gk) ▷ (g₃' ≫ g₃)) ⊗≫
          (yy ≫ z) ◁ (W₁ ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫ (yy ≫ z ≫ g₁) ◁ (m₇' ▷ g₃) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((𝟙 _ ⊗≫ XE ▷ e ⊗≫ yy ◁ Nat₅ ⊗≫ 𝟙 _ : s₀ ≫ e ⟶ yy ≫ z ≫ gk) ▷ 𝟙 _ ≫ (yy ≫ z ≫ gk) ◁ W) ⊗≫
          (yy ≫ z) ◁ (W₁ ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫ (yy ≫ z ≫ g₁) ◁ (m₇' ▷ g₃) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ XE ▷ e ⊗≫
          (yy ◁ (𝟙 _ ⊗≫ Nat₅ ⊗≫
              z ◁ (𝟙 _ ⊗≫ gk ◁ W ⊗≫ W₁ ▷ (gk ≫ g₃' ≫ g₃) ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ : gk ⟶ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ :
              y₅ ≫ e ⟶ z ≫ g₁ ≫ gφ ≫ g₃) ≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ XE ▷ e ⊗≫
          (Q ▷ (y₅ ≫ e) ≫
            ζ ◁ (𝟙 _ ⊗≫ Nat₅ ⊗≫
              z ◁ (𝟙 _ ⊗≫ gk ◁ W ⊗≫ W₁ ▷ (gk ≫ g₃' ≫ g₃) ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _ : gk ⟶ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ :
              y₅ ≫ e ⟶ z ≫ g₁ ≫ gφ ≫ g₃)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hW]; bicategory

end Generic

end Cattrace.MonoidalBicategory
