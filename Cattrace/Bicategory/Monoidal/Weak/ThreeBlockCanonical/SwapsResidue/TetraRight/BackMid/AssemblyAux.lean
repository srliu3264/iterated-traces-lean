import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: two interchange lemmas for the instance

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/AssemblyAux` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

* `back_mid_pair_iso_transport`: the hypothesis `H3` of the assembly for cells that carry an iso `T` of the middle letter (the unit constraint
  `tensorIdRight` of `rebracketPostB` and its inverse in `swapsResidueLinkRightMid`): `T` passes `pentVar₂⁻¹` and cancels `T⁻¹`;
* `counit_split_exchange`: the counit cell `E` passes the splitting `Sp` of the letter behind it.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- `H3` with an iso `T : k₀ ≅ k₁'` of the middle letter inserted behind `ni` and removed in front of `Ni` (one interchange, `T ; T⁻¹`). -/
theorem back_mid_pair_iso_transport {O₁₂ O₁₃ O₁₄ O₁₅ O₁₆ O₁₇ O₁₈ : C} {y₃ : O₁₂ ⟶ O₁₃} {y₄ : O₁₃ ⟶ O₁₄} {z : O₁₄ ⟶ O₁₇}
    {r₂ : O₁₅ ⟶ O₁₂} {aS₂ : O₁₂ ⟶ O₁₅} {k₀ k₁' : O₁₅ ⟶ O₁₆} {aT' : O₁₆ ⟶ O₁₃} {aT : O₁₃ ⟶ O₁₆} {v₂ : O₁₆ ⟶ O₁₈}
    {g₁' : O₁₈ ⟶ O₁₇} {g₁ : O₁₇ ⟶ O₁₈}
    (η₂ : 𝟙 O₁₂ ⟶ aS₂ ≫ r₂) (ni : r₂ ≫ y₃ ⟶ k₀ ≫ aT') (T : k₀ ≅ k₁') (V₂i : aT' ≫ y₄ ≫ z ⟶ v₂ ≫ g₁') (Ni : aS₂ ≫ k₀ ⟶ y₃ ≫ aT)
    (π₃i : aT ≫ v₂ ⟶ y₄ ≫ z ≫ g₁) (W₁ : 𝟙 O₁₇ ⟶ g₁ ≫ g₁')
    (hP3 : (𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (ni ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₀) ◁ V₂i ⊗≫ Ni ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫
        𝟙 _ : y₃ ≫ y₄ ≫ z ⟶ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') = 𝟙 _ ⊗≫ (y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ ((ni ≫ T.hom ▷ aT') ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₁') ◁ V₂i ⊗≫
        (aS₂ ◁ T.inv ≫ Ni) ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ : y₃ ≫ y₄ ≫ z ⟶ y₃ ≫ y₄ ≫ z ≫ g₁ ≫ g₁') =
      𝟙 _ ⊗≫ (y₃ ≫ y₄ ≫ z) ◁ W₁ ⊗≫ 𝟙 _ := by
  rw [← hP3]
  calc _ = 𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (ni ▷ (y₄ ≫ z)) ⊗≫ aS₂ ◁ (T.hom ▷ (aT' ≫ y₄ ≫ z) ≫ k₁' ◁ V₂i) ⊗≫
          aS₂ ◁ (T.inv ▷ (v₂ ≫ g₁')) ⊗≫ Ni ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (ni ▷ (y₄ ≫ z)) ⊗≫ aS₂ ◁ (k₀ ◁ V₂i ≫ T.hom ▷ (v₂ ≫ g₁')) ⊗≫
          aS₂ ◁ (T.inv ▷ (v₂ ≫ g₁')) ⊗≫ Ni ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ η₂ ▷ (y₃ ≫ y₄ ≫ z) ⊗≫ aS₂ ◁ (ni ▷ (y₄ ≫ z)) ⊗≫ (aS₂ ≫ k₀) ◁ V₂i ⊗≫
          aS₂ ◁ ((T.hom ≫ T.inv) ▷ (v₂ ≫ g₁')) ⊗≫ Ni ▷ (v₂ ≫ g₁') ⊗≫ y₃ ◁ (π₃i ▷ g₁') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- The counit cell `E : l ≫ y₁ ⟶ 𝟙` passes a cell `Sp` on the letter behind it. -/
theorem counit_split_exchange {O₀ O₁ O₂ : C} {l : O₀ ⟶ O₁} {y₁ : O₁ ⟶ O₀} {cc : O₁ ⟶ O₂} {R yr : O₀ ⟶ O₂}
    (Xa : cc ⟶ y₁ ≫ R) (Sp : R ⟶ yr) (E : l ≫ y₁ ⟶ 𝟙 O₀) :
    (𝟙 _ ⊗≫ l ◁ (Xa ≫ y₁ ◁ Sp) ⊗≫ E ▷ yr ⊗≫ 𝟙 _ : l ≫ cc ⟶ yr) = 𝟙 _ ⊗≫ l ◁ Xa ⊗≫ E ▷ R ⊗≫ Sp ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ l ◁ Xa ⊗≫ ((l ≫ y₁) ◁ Sp ≫ E ▷ yr) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ l ◁ Xa ⊗≫ (E ▷ R ≫ 𝟙 _ ◁ Sp) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Generic

end Cattrace.MonoidalBicategory
