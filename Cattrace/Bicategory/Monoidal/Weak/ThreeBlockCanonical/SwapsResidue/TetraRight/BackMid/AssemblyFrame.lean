import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: assembly, stage I (the frame cells and the first inverse pairs)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/AssemblyFrame` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The first twelve cells of `tetraRightBackMidCells` (up to the counit `cancelInner`, which stays) on abstract cells of a plain bicategory:
`Fr₁` = `pentShiftRight` then the frame cell, `Fr₂` = the inverse frame cell then `π⁻¹` (their composite is the unit `W`, `hFr`), the unit
`ηs`, the naturality cell `n` of `a•` (inverted, then itself), the unit `wH`, the tensorator `mi` (itself, then inverted), the cell `X`
(`chiSimp` under `− ⊗ U_Y`).

* `back_mid_frame_cancel`: the three inverse pairs cancel after interchange; what is left is `ηs`, `wH`, `W` and `X`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {O₀ O₁ O₂ O₄ O₅ O₉ O₁₀ O₁₁ : C}

/-- Stage I of the assembly (module docstring). Letters: `l x c e` the source word, `u` the letter pair opened by the unit `W`, `q` the word
between the frame cells, `a a'`, `b b'` the letter pairs opened by `ηs`, `wH`, `h w` the letters of the naturality cell `n`, `m` the merged
letter, `y` the target of `X`. -/
theorem back_mid_frame_cancel {l : O₀ ⟶ O₁} {x : O₁ ⟶ O₂} {c : O₂ ⟶ O₄} {e : O₄ ⟶ O₅} {u : O₅ ⟶ O₅} {q : O₂ ⟶ O₅}
    {a : O₀ ⟶ O₉} {a' : O₉ ⟶ O₀} {h : O₉ ⟶ O₁₀} {w : O₁₀ ⟶ O₁} {b : O₉ ⟶ O₁₁} {b' : O₁₁ ⟶ O₉} {m : O₁₁ ⟶ O₁₀} {y : O₁ ⟶ O₄}
    (Fr₁ : c ≫ e ⟶ q) (Fr₂ : q ⟶ c ≫ e ≫ u) (W : 𝟙 O₅ ⟶ u) (hFr : Fr₁ ≫ Fr₂ = 𝟙 _ ⊗≫ (c ≫ e) ◁ W ⊗≫ 𝟙 _)
    (ηs : 𝟙 O₀ ⟶ a ≫ a') (n : h ≫ w ≅ a' ≫ l) (wH : 𝟙 O₉ ⟶ b ≫ b') (mi : b' ≫ h ≅ m) (X : x ≫ c ⟶ y) :
    (𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫ ηs ▷ (l ≫ x ≫ q) ⊗≫ a ◁ (n.inv ▷ (x ≫ q)) ⊗≫ a ◁ (wH ▷ (h ≫ w ≫ x ≫ q)) ⊗≫
        (a ≫ b) ◁ (mi.hom ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b) ◁ (mi.inv ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b ≫ b' ≫ h ≫ w ≫ x) ◁ Fr₂ ⊗≫
        (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ u)) ⊗≫ (a ≫ b ≫ b') ◁ (n.hom ▷ (y ≫ e ≫ u)) ⊗≫ 𝟙 _ :
      l ≫ x ≫ c ≫ e ⟶ a ≫ b ≫ b' ≫ a' ≫ l ≫ y ≫ e ≫ u) =
      𝟙 _ ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e) ⊗≫ a ◁ (wH ▷ (a' ≫ l ≫ x ≫ c ≫ e)) ⊗≫ (a ≫ b ≫ b' ≫ a' ≫ l ≫ x ≫ c ≫ e) ◁ W ⊗≫
        (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫ ηs ▷ (l ≫ x ≫ q) ⊗≫ a ◁ (n.inv ▷ (x ≫ q)) ⊗≫ a ◁ (wH ▷ (h ≫ w ≫ x ≫ q)) ⊗≫
          (a ≫ b) ◁ ((mi.hom ≫ mi.inv) ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b ≫ b' ≫ h ≫ w ≫ x) ◁ Fr₂ ⊗≫
          (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ u)) ⊗≫ (a ≫ b ≫ b') ◁ (n.hom ▷ (y ≫ e ≫ u)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫
          ((𝟙 _ ⊗≫ ηs ▷ l ⊗≫ a ◁ n.inv ⊗≫ a ◁ (wH ▷ (h ≫ w)) ⊗≫ 𝟙 _ : l ⟶ a ≫ b ≫ b' ≫ h ≫ w) ▷ (x ≫ q) ≫
            (a ≫ b ≫ b' ≫ h ≫ w) ◁ (x ◁ Fr₂)) ⊗≫
          (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ u)) ⊗≫ (a ≫ b ≫ b') ◁ (n.hom ▷ (y ≫ e ≫ u)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫
          (l ◁ (x ◁ Fr₂) ≫
            (𝟙 _ ⊗≫ ηs ▷ l ⊗≫ a ◁ n.inv ⊗≫ a ◁ (wH ▷ (h ≫ w)) ⊗≫ 𝟙 _ : l ⟶ a ≫ b ≫ b' ≫ h ≫ w) ▷ (x ≫ c ≫ e ≫ u)) ⊗≫
          (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ u)) ⊗≫ (a ≫ b ≫ b') ◁ (n.hom ▷ (y ≫ e ≫ u)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (l ≫ x) ◁ (Fr₁ ≫ Fr₂) ⊗≫
          (𝟙 _ ⊗≫ ηs ▷ l ⊗≫ a ◁ n.inv ⊗≫ a ◁ (wH ▷ (h ≫ w)) ⊗≫ 𝟙 _ : l ⟶ a ≫ b ≫ b' ≫ h ≫ w) ▷ (x ≫ c ≫ e ≫ u) ⊗≫
          (a ≫ b ≫ b') ◁ ((h ≫ w) ◁ (X ▷ (e ≫ u)) ≫ n.hom ▷ (y ≫ e ≫ u)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ x) ◁ (𝟙 _ ⊗≫ (c ≫ e) ◁ W ⊗≫ 𝟙 _ : c ≫ e ⟶ c ≫ e ≫ u) ⊗≫
          (𝟙 _ ⊗≫ ηs ▷ l ⊗≫ a ◁ n.inv ⊗≫ a ◁ (wH ▷ (h ≫ w)) ⊗≫ 𝟙 _ : l ⟶ a ≫ b ≫ b' ≫ h ≫ w) ▷ (x ≫ c ≫ e ≫ u) ⊗≫
          (a ≫ b ≫ b') ◁ (n.hom ▷ ((x ≫ c) ≫ e ≫ u) ≫ (a' ≫ l) ◁ (X ▷ (e ≫ u))) ⊗≫ 𝟙 _ := by
        rw [hFr, whisker_exchange]
    _ = 𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e ≫ u) ⊗≫ a ◁ (n.inv ▷ (x ≫ c ≫ e ≫ u)) ⊗≫
          a ◁ (wH ▷ ((h ≫ w) ≫ x ≫ c ≫ e ≫ u) ≫ (b ≫ b') ◁ (n.hom ▷ (x ≫ c ≫ e ≫ u))) ⊗≫
          (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e ≫ u) ⊗≫ a ◁ (n.inv ▷ (x ≫ c ≫ e ≫ u)) ⊗≫
          a ◁ (𝟙 _ ◁ (n.hom ▷ (x ≫ c ≫ e ≫ u)) ≫ wH ▷ ((a' ≫ l) ≫ x ≫ c ≫ e ≫ u)) ⊗≫
          (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e ≫ u) ⊗≫ a ◁ ((n.inv ≫ n.hom) ▷ (x ≫ c ≫ e ≫ u)) ⊗≫
          a ◁ (wH ▷ (a' ≫ l ≫ x ≫ c ≫ e ≫ u)) ⊗≫ (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((l ≫ x ≫ c ≫ e) ◁ W ≫
            (𝟙 _ ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e) ⊗≫ a ◁ (wH ▷ (a' ≫ l ≫ x ≫ c ≫ e)) ⊗≫ 𝟙 _ :
              l ≫ x ≫ c ≫ e ⟶ a ≫ b ≫ b' ≫ a' ≫ l ≫ x ≫ c ≫ e) ▷ u) ⊗≫
          (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫
          ((𝟙 _ ⊗≫ ηs ▷ (l ≫ x ≫ c ≫ e) ⊗≫ a ◁ (wH ▷ (a' ≫ l ≫ x ≫ c ≫ e)) ⊗≫ 𝟙 _ :
              l ≫ x ≫ c ≫ e ⟶ a ≫ b ≫ b' ≫ a' ≫ l ≫ x ≫ c ≫ e) ▷ 𝟙 _ ≫ (a ≫ b ≫ b' ≫ a' ≫ l ≫ x ≫ c ≫ e) ◁ W) ⊗≫
          (a ≫ b ≫ b' ≫ a' ≫ l) ◁ (X ▷ (e ≫ u)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Generic

end Cattrace.MonoidalBicategory
