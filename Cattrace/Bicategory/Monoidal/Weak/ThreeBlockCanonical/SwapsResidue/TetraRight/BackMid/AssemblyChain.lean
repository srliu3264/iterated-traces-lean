import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyPairs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyNormal

/-!
# The right tetrahedron T2 of (Σ), region B2: the assembly on abstract cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/AssemblyChain` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

* `back_mid_chain`: the twenty-one grouped cells of `tetraRightBackMidCells` (plain bicategory, abstract cells) are the normal form
  `NF₁ ; Nat₅ ; NF₃`, from the three stages `back_mid_frame_cancel`, `back_mid_pairs_reorder` (with `back_mid_pairs_units`) and
  `back_mid_normal_form`; the units `ηs`, `wH` pass behind `W ; X ; E` (one interchange).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]
  {O₀ O₁ O₂ O₄ O₅ O₇ O₉ O₁₀ O₁₁ O₁₂ O₁₃ O₁₄ O₁₅ O₁₆ O₁₇ O₁₈ : C}

/-- The assembly (module docstring; letters and cells as in the three stage lemmas). -/
theorem back_mid_chain {l : O₀ ⟶ O₁} {x : O₁ ⟶ O₂} {c : O₂ ⟶ O₄} {e : O₄ ⟶ O₅} {g₃' : O₅ ⟶ O₇} {g₃ : O₇ ⟶ O₅} {q : O₂ ⟶ O₅}
    {a : O₀ ⟶ O₉} {a' : O₉ ⟶ O₀} {h : O₉ ⟶ O₁₀} {w : O₁₀ ⟶ O₁} {b : O₉ ⟶ O₁₁} {b' : O₁₁ ⟶ O₉} {m : O₁₁ ⟶ O₁₀}
    {y₁ : O₁ ⟶ O₀} {y₂ : O₀ ⟶ O₁₂} {y₃ : O₁₂ ⟶ O₁₃} {y₄ : O₁₃ ⟶ O₁₄} {y₅ : O₁₄ ⟶ O₄}
    {r₁ : O₁₁ ⟶ O₁₅} {r₂ : O₁₅ ⟶ O₁₂} {aS₂ : O₁₂ ⟶ O₁₅} {k₁' : O₁₅ ⟶ O₁₆} {aT' : O₁₆ ⟶ O₁₃} {aT : O₁₃ ⟶ O₁₆}
    {z : O₁₄ ⟶ O₁₇} {gk : O₁₇ ⟶ O₅} {v₂ : O₁₆ ⟶ O₁₈} {g₁' : O₁₈ ⟶ O₁₇} {g₁ : O₁₇ ⟶ O₁₈} {gφ : O₁₈ ⟶ O₇} {ζ : O₀ ⟶ O₁₄}
    (Fr₁ : c ≫ e ⟶ q) (Fr₂ : q ⟶ c ≫ e ≫ g₃' ≫ g₃) (W : 𝟙 O₅ ⟶ g₃' ≫ g₃)
    (hFr : Fr₁ ≫ Fr₂ = 𝟙 _ ⊗≫ (c ≫ e) ◁ W ⊗≫ 𝟙 _)
    (ηs : 𝟙 O₀ ⟶ a ≫ a') (n : h ≫ w ≅ a' ≫ l) (wH : 𝟙 O₉ ⟶ b ≫ b') (mi : b' ≫ h ≅ m)
    (X : x ≫ c ⟶ y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅) (E : l ≫ y₁ ⟶ 𝟙 O₀)
    (R : b' ≫ a' ≫ y₂ ⟶ r₁ ≫ r₂) (b₄ : r₂ ≫ y₃ ⟶ k₁' ≫ aT') (Nat₅ : y₅ ≫ e ⟶ z ≫ gk) (V₂i : aT' ≫ y₄ ≫ z ⟶ v₂ ≫ g₁')
    (m₇' : g₁' ≫ gk ≫ g₃' ⟶ gφ) (V₁i : a ≫ b ≫ r₁ ⟶ y₂ ≫ aS₂) (m₂₃ : aS₂ ≫ k₁' ⟶ y₃ ≫ aT) (π₃i : aT ≫ v₂ ⟶ y₄ ≫ z ≫ g₁)
    (Q : y₂ ≫ y₃ ≫ y₄ ⟶ ζ) (η₂ : 𝟙 O₁₂ ⟶ aS₂ ≫ r₂) (W₁ : 𝟙 O₁₇ ⟶ g₁ ≫ g₁')
    (H2 : (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ ηs ⊗≫ a ◁ (wH ▷ a') ⊗≫ 𝟙 _ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') ▷ y₂ ⊗≫ (a ≫ b) ◁ R ⊗≫ V₁i ▷ r₂ ⊗≫ 𝟙 _ :
      y₂ ⟶ y₂ ≫ aS₂ ≫ r₂) = 𝟙 _ ⊗≫ y₂ ◁ η₂ ⊗≫ 𝟙 _)
    (H3 : (𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (b₄ ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₁') ◁ V₂i ⊗≫ m₂₃ ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫
        𝟙 _ : y₃ ≫ y₄ ≫ z ⟶ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') = 𝟙 _ ⊗≫ (y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _)
    (NF₁ : l ≫ x ≫ c ⟶ ζ ≫ y₅) (h4 : NF₁ = 𝟙 _ ⊗≫ l ◁ X ⊗≫ E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅) ⊗≫ Q ▷ y₅ ⊗≫ 𝟙 _)
    (NF₃ : gk ⟶ g₁ ≫ gφ ≫ g₃) (h5 : NF₃ = 𝟙 _ ⊗≫ W₁ ▷ gk ⊗≫ (g₁ ≫ g₁' ≫ gk) ◁ W ⊗≫ g₁ ◁ (m₇' ▷ g₃) ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫ ηs ▷ (l ≫ x ≫ q) ⊗≫ a ◁ (n.inv ▷ (x ≫ q)) ⊗≫ a ◁ (wH ▷ (h ≫ w ≫ x ≫ q)) ⊗≫
        (a ≫ b) ◁ (mi.hom ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b) ◁ (mi.inv ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b ≫ b' ≫ h ≫ w ≫ x) ◁ Fr₂ ⊗≫
        (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ g₃' ≫ g₃)) ⊗≫
        (a ≫ b ≫ b') ◁ (n.hom ▷ (y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
        (a ≫ b ≫ b' ≫ a') ◁ (E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
        (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁) ◁ (b₄ ▷ (y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
        (a ≫ b ≫ r₁ ≫ k₁' ≫ aT' ≫ y₄) ◁ (Nat₅ ▷ (g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁ ≫ k₁') ◁ (V₂i ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫
        (a ≫ b ≫ r₁ ≫ k₁' ≫ v₂) ◁ (m₇' ▷ g₃) ⊗≫ V₁i ▷ (k₁' ≫ v₂ ≫ gφ ≫ g₃) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ gφ ≫ g₃)) ⊗≫
        (y₂ ≫ y₃) ◁ (π₃i ▷ (gφ ≫ g₃)) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ :
      l ≫ x ≫ c ≫ e ⟶ ζ ≫ z ≫ g₁ ≫ gφ ≫ g₃) =
      𝟙 _ ⊗≫ NF₁ ▷ e ⊗≫ ζ ◁ Nat₅ ⊗≫ (ζ ≫ z) ◁ NF₃ ⊗≫ 𝟙 _ := by
  -- stage I
  have hI := back_mid_frame_cancel Fr₁ Fr₂ W (hFr.trans (by bicategory)) ηs n wH mi X
  -- stage II, with the hypothesis from the two pairs
  have hP := back_mid_pairs_units (𝟙 _ ⊗≫ ηs ⊗≫ a ◁ (wH ▷ a') ⊗≫ 𝟙 _ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') R V₁i η₂ b₄ V₂i m₂₃ π₃i W₁
    (H2.trans (by bicategory)) (H3.trans (by bicategory))
  have hII := back_mid_pairs_reorder
    (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ ηs ⊗≫ a ◁ (wH ▷ a') ⊗≫ 𝟙 _ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') ▷ (y₂ ≫ y₃) ⊗≫ (a ≫ b) ◁ (R ▷ y₃) ⊗≫
      (a ≫ b ≫ r₁) ◁ b₄ ⊗≫ 𝟙 _ : y₂ ≫ y₃ ⟶ (a ≫ b ≫ r₁ ≫ k₁') ≫ aT')
    V₂i
    (𝟙 _ ⊗≫ V₁i ▷ (k₁' ≫ v₂) ⊗≫ y₂ ◁ (m₂₃ ▷ v₂) ⊗≫ (y₂ ≫ y₃) ◁ π₃i ⊗≫ 𝟙 _ :
      (a ≫ b ≫ r₁ ≫ k₁') ≫ v₂ ⟶ y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁)
    Nat₅ m₇' W₁ (Eq.trans (by bicategory) (hP.trans (by bicategory)))
  -- stage III
  have hIII := back_mid_normal_form
    (𝟙 _ ⊗≫ l ◁ X ⊗≫ E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅) ⊗≫ 𝟙 _ : l ≫ x ≫ c ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ y₅) W
    (𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z) ◁ (W₁ ▷ (gk ≫ g₃')) ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ◁ m₇' ⊗≫ 𝟙 _ :
      (y₂ ≫ y₃ ≫ y₄) ≫ y₅ ≫ e ≫ g₃' ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ z ≫ g₁ ≫ gφ)
    Q Nat₅ W₁ m₇' NF₁ NF₃ (by bicategory) (h4.trans (by bicategory)) (h5.trans (by bicategory))
  -- the chain
  calc _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ (l ≫ x) ◁ Fr₁ ⊗≫ ηs ▷ (l ≫ x ≫ q) ⊗≫ a ◁ (n.inv ▷ (x ≫ q)) ⊗≫ a ◁ (wH ▷ (h ≫ w ≫ x ≫ q)) ⊗≫
            (a ≫ b) ◁ (mi.hom ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b) ◁ (mi.inv ▷ (w ≫ x ≫ q)) ⊗≫ (a ≫ b ≫ b' ≫ h ≫ w ≫ x) ◁ Fr₂ ⊗≫
            (a ≫ b ≫ b' ≫ h ≫ w) ◁ (X ▷ (e ≫ g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ b') ◁ (n.hom ▷ ((y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅) ≫ e ≫ g₃' ≫ g₃)) ⊗≫
            𝟙 _ : l ≫ x ≫ c ≫ e ⟶ a ≫ b ≫ b' ≫ a' ≫ l ≫ (y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅) ≫ e ≫ g₃' ≫ g₃) ⊗≫
          (a ≫ b ≫ b' ≫ a') ◁ (E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁) ◁ (b₄ ▷ (y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ aT' ≫ y₄) ◁ (Nat₅ ▷ (g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁ ≫ k₁') ◁ (V₂i ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ v₂) ◁ (m₇' ▷ g₃) ⊗≫ V₁i ▷ (k₁' ≫ v₂ ≫ gφ ≫ g₃) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ gφ ≫ g₃)) ⊗≫
          (y₂ ≫ y₃) ◁ (π₃i ▷ (gφ ≫ g₃)) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((𝟙 _ ⊗≫ ηs ⊗≫ a ◁ (wH ▷ a') ⊗≫ 𝟙 _ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') ▷ (l ≫ x ≫ c ≫ e) ≫
            (a ≫ b ≫ b' ≫ a') ◁ (𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫ l ◁ (X ▷ (e ≫ g₃' ≫ g₃)) ⊗≫
              E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃) ⊗≫ 𝟙 _ : l ≫ x ≫ c ≫ e ⟶ y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁) ◁ (b₄ ▷ (y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ aT' ≫ y₄) ◁ (Nat₅ ▷ (g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁ ≫ k₁') ◁ (V₂i ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ v₂) ◁ (m₇' ▷ g₃) ⊗≫ V₁i ▷ (k₁' ≫ v₂ ≫ gφ ≫ g₃) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ gφ ≫ g₃)) ⊗≫
          (y₂ ≫ y₃) ◁ (π₃i ▷ (gφ ≫ g₃)) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ := by
        rw [hI]; bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ (𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫ l ◁ (X ▷ (e ≫ g₃' ≫ g₃)) ⊗≫
              E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃) ⊗≫ 𝟙 _ : l ≫ x ≫ c ≫ e ⟶ y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃) ≫
            (𝟙 _ ⊗≫ ηs ⊗≫ a ◁ (wH ▷ a') ⊗≫ 𝟙 _ : 𝟙 O₀ ⟶ a ≫ b ≫ b' ≫ a') ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b) ◁ (R ▷ (y₃ ≫ y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁) ◁ (b₄ ▷ (y₄ ≫ y₅ ≫ e ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ aT' ≫ y₄) ◁ (Nat₅ ▷ (g₃' ≫ g₃)) ⊗≫ (a ≫ b ≫ r₁ ≫ k₁') ◁ (V₂i ▷ (gk ≫ g₃' ≫ g₃)) ⊗≫
          (a ≫ b ≫ r₁ ≫ k₁' ≫ v₂) ◁ (m₇' ▷ g₃) ⊗≫ V₁i ▷ (k₁' ≫ v₂ ≫ gφ ≫ g₃) ⊗≫ y₂ ◁ (m₂₃ ▷ (v₂ ≫ gφ ≫ g₃)) ⊗≫
          (y₂ ≫ y₃) ◁ (π₃i ▷ (gφ ≫ g₃)) ⊗≫ Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫
          (𝟙 _ ⊗≫ l ◁ X ⊗≫ E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅) ⊗≫ 𝟙 _ : l ≫ x ≫ c ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ y₅) ▷ (e ≫ g₃' ≫ g₃) ⊗≫
          (𝟙 _ ⊗≫ (y₂ ≫ y₃ ≫ y₄) ◁ (Nat₅ ▷ g₃') ⊗≫ (y₂ ≫ y₃ ≫ y₄ ≫ z) ◁ (W₁ ▷ (gk ≫ g₃')) ⊗≫
            (y₂ ≫ y₃ ≫ y₄ ≫ z ≫ g₁) ◁ m₇' ⊗≫ 𝟙 _ :
            (y₂ ≫ y₃ ≫ y₄) ≫ y₅ ≫ e ≫ g₃' ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ z ≫ g₁ ≫ gφ) ▷ g₃ ⊗≫
          Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ :=
        Eq.trans (by bicategory) ((congrArg (fun t => (𝟙 _ ⊗≫ (l ≫ x ≫ c ≫ e) ◁ W ⊗≫
          (𝟙 _ ⊗≫ l ◁ X ⊗≫ E ▷ (y₂ ≫ y₃ ≫ y₄ ≫ y₅) ⊗≫ 𝟙 _ : l ≫ x ≫ c ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ y₅) ▷ (e ≫ g₃' ≫ g₃) ⊗≫
          (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ : (y₂ ≫ y₃ ≫ y₄) ≫ y₅ ≫ e ≫ g₃' ⟶ (y₂ ≫ y₃ ≫ y₄) ≫ z ≫ g₁ ≫ gφ) ▷ g₃ ⊗≫
          Q ▷ (z ≫ g₁ ≫ gφ ≫ g₃) ⊗≫ 𝟙 _ : l ≫ x ≫ c ≫ e ⟶ ζ ≫ z ≫ g₁ ≫ gφ ≫ g₃)) hII).trans (by bicategory))
    _ = 𝟙 _ ⊗≫ NF₁ ▷ e ⊗≫ ζ ◁ Nat₅ ⊗≫ (ζ ≫ z) ◁ NF₃ ⊗≫ 𝟙 _ :=
        Eq.trans (by bicategory) ((congrArg (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ : l ≫ x ≫ c ≫ e ⟶ ζ ≫ z ≫ g₁ ≫ gφ ≫ g₃)) hIII).trans
          (by bicategory))

end Generic

end Cattrace.MonoidalBicategory
