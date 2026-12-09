import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The residue (Σ), middle tetrahedron T3: the mate relation of `pentRev` and `pentagonCell` on abstract letters

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §10, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

A statement about pastings in an arbitrary bicategory, with the associators replaced by letters, so that every exchange of two
2-cells is stated on the two cells alone: `pentRev_pentagonCell_mate_pasting` — the mate relation between a reversed pentagonator `π`
and its pentagon cell `pc`, read from the side of the counit.

The proof is generated (`gen_top_pasting.py`, `absgen.py` in the sandbox of the hand): each step regroups the composite so that two
cells at disjoint places, or the left side of a hypothesis, stand alone (`bicategory`), then rewrites (`whisker_exchange`, the
hypothesis, `Iso.inv_hom_id`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

/-- The mate relation of a reversed pentagonator and its pentagon cell, from the side of the counit, on abstract letters. In the words of
the associator: `h = U ⊗ a•`, `h' = U ⊗ a`, `vv`, `ww`, `k` associators `a•`, `l = a• ⊗ U`, `w' = a`; `U` the counit of `h`, `Hw` the unit and
`εwi` the inverse counit of `w'`, `π : h ≫ k ≫ l ≅ vv ≫ ww` the reversed pentagonator, `pc : k ≫ l ≫ w' ≅ h' ≫ vv` the pentagon cell. If `π` is
`pc` between the unit of `w'` and the counit of `h` (`hπ`) and `(Hw, εwi)` satisfy the triangle identity on `w'` (`htri`), then opening
`h ≫ h'` in front of `vv` and applying `pc⁻¹` is opening `ww ≫ w'` behind `vv` and applying `π⁻¹`. Proof: compose the left side with
`π ; π⁻¹`, expand `π` by `hπ`, turn the unit of `w'` into its inverse counit (triangle), pass it in front of `pc⁻¹` (exchange), cancel
`pc⁻¹ ; pc`, pass the counit of `h` in front of it (exchange), cancel `U⁻¹ ; U`. -/
theorem pentRev_pentagonCell_mate_pasting {C : Type u} [Bicategory.{w, v} C] {q₁ q₂ t₂ t₄ r₃ : C}
    {h : q₁ ⟶ q₂} {h' : q₂ ⟶ q₁} {vv : q₁ ⟶ t₂} {ww : t₂ ⟶ t₄} {w' : t₄ ⟶ t₂} {k : q₂ ⟶ r₃} {l : r₃ ⟶ t₄}
    (U : h ≫ h' ≅ 𝟙 q₁) (pc : k ≫ l ≫ w' ≅ h' ≫ vv) (π : h ≫ k ≫ l ≅ vv ≫ ww) (Hw : 𝟙 t₄ ≅ w' ≫ ww) (εwi : 𝟙 t₂ ⟶ ww ≫ w')
    (hπ : 𝟙 (h ≫ k ≫ l) ⊗≫ π.hom ⊗≫ 𝟙 (vv ≫ ww) = 𝟙 (h ≫ k ≫ l) ⊗≫ (h ≫ k ≫ l) ◁ Hw.hom ⊗≫ h ◁ (pc.hom ▷ ww) ⊗≫ U.hom ▷ (vv ≫ ww) ⊗≫ 𝟙 (vv ≫ ww))
    (htri : 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ 𝟙 (w') = 𝟙 (w')) :
    𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') =
      𝟙 (vv) ⊗≫ vv ◁ εwi ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by
  have htw : 𝟙 (w') ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by
    have hA : 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') =
        𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by
      calc 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w')
          = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := rfl
        _ = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ ((Hw.inv ≫ Hw.hom) ▷ w') ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by bicategory
        _ = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ (𝟙 (w' ≫ ww) ▷ w') ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by rw [Iso.inv_hom_id]
        _ = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by bicategory
    have hB : 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') =
        𝟙 (w') ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by
      calc 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w')
          = 𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := rfl
        _ = 𝟙 (w') ⊗≫ ((𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ Hw.inv ▷ w' ⊗≫ 𝟙 (w'))) ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by bicategory
        _ = 𝟙 (w') ⊗≫ ((𝟙 (w'))) ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by rw [htri]
        _ = 𝟙 (w') ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w') := by bicategory
    exact hB.symm.trans hA
  have hA : 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') =
      𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by
    calc 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w')
        = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := rfl
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ ((π.hom ≫ π.inv) ▷ w') ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ (𝟙 (h ≫ k ≫ l) ▷ w') ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [Iso.hom_inv_id]
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
  have hB : 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') =
      𝟙 (vv) ⊗≫ vv ◁ εwi ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by
    calc 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w')
        = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ π.hom ▷ w' ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := rfl
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ ((𝟙 (h ≫ k ≫ l) ⊗≫ π.hom ⊗≫ 𝟙 (vv ≫ ww)) ▷ w') ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ ((𝟙 (h ≫ k ≫ l) ⊗≫ (h ≫ k ≫ l) ◁ Hw.hom ⊗≫ h ◁ (pc.hom ▷ ww) ⊗≫ U.hom ▷ (vv ≫ ww) ⊗≫ 𝟙 (vv ≫ ww)) ▷ w')
            ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [hπ]
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ ((h ≫ k ≫ l) ◁ (𝟙 (w') ⊗≫ Hw.hom ▷ w' ⊗≫ 𝟙 (w' ≫ ww ≫ w'))) ⊗≫ h ◁ (pc.hom ▷ (ww ≫ w')) ⊗≫ U.hom ▷ (vv
            ≫ ww ≫ w') ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ h ◁ pc.inv ⊗≫ ((h ≫ k ≫ l) ◁ (𝟙 (w') ⊗≫ w' ◁ εwi ⊗≫ 𝟙 (w' ≫ ww ≫ w'))) ⊗≫ h ◁ (pc.hom ▷ (ww ≫ w')) ⊗≫ U.hom ▷ (vv
            ≫ ww ≫ w') ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [htw]
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ (h ◁ ((pc.inv) ▷ (𝟙 t₂) ≫ (k ≫ l ≫ w') ◁ (εwi))) ⊗≫ h ◁ (pc.hom ▷ (ww ≫ w')) ⊗≫ U.hom ▷ (vv ≫ ww ≫ w') ⊗≫ π.inv ▷ w'
            ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ (h ◁ ((h' ≫ vv) ◁ (εwi) ≫ (pc.inv) ▷ (ww ≫ w'))) ⊗≫ h ◁ (pc.hom ▷ (ww ≫ w')) ⊗≫ U.hom ▷ (vv ≫ ww ≫ w') ⊗≫ π.inv ▷ w'
            ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [← whisker_exchange]
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ (h ≫ h' ≫ vv) ◁ εwi ⊗≫ (h ◁ ((pc.inv ≫ pc.hom) ▷ (ww ≫ w'))) ⊗≫ U.hom ▷ (vv ≫ ww ≫ w') ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k
            ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ (h ≫ h' ≫ vv) ◁ εwi ⊗≫ (h ◁ (𝟙 (h' ≫ vv) ▷ (ww ≫ w'))) ⊗≫ U.hom ▷ (vv ≫ ww ≫ w') ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [Iso.inv_hom_id]
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ ((((h ≫ h') ≫ vv) ◁ (εwi) ≫ (U.hom ▷ vv) ▷ (ww ≫ w'))) ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ U.inv ▷ vv ⊗≫ (((U.hom ▷ vv) ▷ (𝟙 t₂) ≫ ((𝟙 q₁) ≫ vv) ◁ (εwi))) ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [whisker_exchange]
      _ = 𝟙 (vv) ⊗≫ ((U.inv ≫ U.hom) ▷ vv) ⊗≫ vv ◁ εwi ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
      _ = 𝟙 (vv) ⊗≫ (𝟙 (𝟙 q₁) ▷ vv) ⊗≫ vv ◁ εwi ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by rw [Iso.inv_hom_id]
      _ = 𝟙 (vv) ⊗≫ vv ◁ εwi ⊗≫ π.inv ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') := by bicategory
  exact hA.symm.trans hB

end Cattrace.BraidedMonoidalBicategory
