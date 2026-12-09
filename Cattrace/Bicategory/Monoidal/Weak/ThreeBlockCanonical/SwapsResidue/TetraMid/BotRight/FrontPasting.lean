import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the pasting of FRONT on abstract letters

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/FrontPasting`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

A statement about pastings in an arbitrary bicategory, with the 1-cells of (Σ) replaced by letters, so that every exchange of two
2-cells is stated on the two cells alone and no coherence step sees a word of (Σ): `swapsResidue_tetraMid_botRight_front_pasting` — region
BR-FRONT from its face window and prism 1 (`TetraMid/BotRight/FrontWindows` proves the two on the same letters); before it,
`swapsResidue_tetraMid_botRight_frontCancel_pasting` — the cancellations of the blocks of the frame iso against the pre cell.

The proofs are generated (`gen_front.py`, `absgen.py` in the sandbox of the hand): each step regroups the composite so that two cells at
disjoint places, or the left side of a hypothesis, stand alone (`bicategory`), then rewrites (`whisker_exchange`, the hypothesis,
`Iso.hom_inv_id`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

/-- The cancellations of region BR-FRONT on abstract letters, on the window behind the cell `Tp` (letters and cells as in
`swapsResidue_tetraMid_botRight_front_pasting`): the blocks `H`, `G` of the frame iso, the cells `ξ₁`, `ξ₂`, `Q`, `νa` and the pre cell `G⁻¹`, `p₈`,
`H⁻¹`, `ε₁` are `ξ₁`, `ξ₂`, `Q`, `νa`, `p₈`, `ε₁`. Proof: `G` passes `ξ₁`, `ξ₂`, `Q`, `νa` (exchanges) and cancels `G⁻¹`; `H⁻¹` passes `p₈`; `H` passes the same
four cells and cancels `H⁻¹`. -/
theorem swapsResidue_tetraMid_botRight_frontCancel_pasting
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ o₁₃ o₁₄ o₁₅ : C}
    {s₁ : o₁ ⟶ o₂} {s₂ : o₂ ⟶ o₃} {s₃ : o₃ ⟶ o₄} {s₄ : o₄ ⟶ o₅} {w₁ : o₅ ⟶ o₆} {w₂ : o₆ ⟶ o₇} {c₈ : o₇ ⟶ o₈} {N : o₈ ⟶ o₉} {R : o₉ ⟶ o₁₀} {p₂ : o₂ ⟶ o₆}
          {CC : o₁ ⟶ o₇} {zd : o₈ ⟶ o₁₁} {ai : o₁₁ ⟶ o₉} {dz : o₇ ⟶ o₁₂} {β₂ : o₁₂ ⟶ o₁₁} {zg : o₁₁ ⟶ o₁₃} {aj : o₁₃ ⟶ o₁₄} {bE : o₁₄ ⟶ o₁₀} {gz : o₁₂ ⟶ o₁₅}
          {β₁ : o₁₅ ⟶ o₁₃} {wp : o₆ ⟶ o₅} {xz : o₅ ⟶ o₁₅}
    (H : s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≅ p₂) (G : s₁ ≫ p₂ ≫ w₂ ≅ CC) (ξ₁ : N ⟶ zd ≫ ai) (ξ₂ : c₈ ≫ zd ⟶ dz ≫ β₂) (Q : ai ≫ R ⟶ zg ≫ aj ≫ bE) (νa : β₂ ≫ zg ⟶ gz
          ≫ β₁) (p₈ : w₂ ≫ dz ≫ gz ⟶ wp ≫ xz) (ε₁ : w₁ ≫ wp ⟶ 𝟙 o₅) :
    𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R) ⊗≫ (CC ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ CC ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE))
          ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE)
          =
      𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai ≫ R))
            ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁
            (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by
  calc 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R) ⊗≫ (CC ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ CC ◁
        (ξ₂ ▷ (ai ≫ R)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE))
        ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE)
      = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R) ⊗≫ (CC ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ CC ◁
            (ξ₂ ▷ (ai ≫ R)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj
            ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁
            ≫ aj ≫ bE) := rfl
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ ((((G.hom ▷ c₈) ▷ (N) ≫ ((CC) ≫ c₈) ◁ (ξ₁)) ▷ R)) ⊗≫ CC ◁
          (ξ₂ ▷ (ai ≫ R)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj
          ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁
          ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (((((s₁ ≫ p₂ ≫ w₂) ≫ c₈) ◁ (ξ₁) ≫ (G.hom ▷ c₈) ▷ (zd ≫ ai)) ▷ R))
          ⊗≫ CC ◁ (ξ₂ ▷ (ai ≫ R)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷
          (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz
          ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ ((((G.hom) ▷ (c₈ ≫ zd)
          ≫ (CC) ◁ (ξ₂)) ▷ (ai ≫ R))) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷
          (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz
          ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ ((((s₁ ≫ p₂ ≫ w₂) ◁
          (ξ₂) ≫ (G.hom) ▷ (dz ≫ β₂)) ▷ (ai ≫ R))) ⊗≫ (CC ≫ dz ≫ β₂) ◁ Q ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫
          (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙
          (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (((G.hom ▷ (dz ≫ β₂)) ▷ (ai ≫ R) ≫ ((CC) ≫ (dz ≫ β₂)) ◁ (Q))) ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj
          ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE))
          ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ ((((s₁ ≫ p₂ ≫ w₂) ≫ (dz ≫ β₂)) ◁ (Q) ≫ (G.hom ▷ (dz ≫ β₂)) ▷ (zg ≫ aj ≫ bE))) ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ G.inv ▷
          (dz ≫ gz ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷
          (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ ((((G.hom ▷ dz) ▷ (β₂ ≫ zg) ≫ ((CC) ≫ dz) ◁ (νa)) ▷ (aj ≫ bE))) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj
          ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE))
          ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (((((s₁ ≫ p₂ ≫ w₂) ≫ dz) ◁ (νa) ≫ (G.hom ▷ dz) ▷ (gz ≫ β₁)) ▷ (aj ≫ bE))) ⊗≫ G.inv ▷ (dz ≫ gz
          ≫ β₁ ≫ aj ≫ bE) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁
          ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ ((G.hom ≫ G.inv) ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫
          (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙
          (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (𝟙 (s₁ ≫ p₂ ≫ w₂) ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫
          (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙
          (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ◁ (((p₂) ◁ (p₈) ≫ (H.inv) ▷ (wp ≫ xz)) ▷ (β₁
          ≫ aj ≫ bE))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷
          (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ◁ (((H.inv) ▷ (w₂ ≫ dz ≫ gz) ≫ (s₂ ≫ s₃ ≫ s₄
          ≫ w₁) ◁ (p₈)) ▷ (β₁ ≫ aj ≫ bE))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ◁ (((H.hom ▷ (w₂ ≫ c₈)) ▷ (N) ≫ ((p₂) ≫ (w₂ ≫ c₈)) ◁ (ξ₁)) ▷ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁
          (ξ₂ ▷ (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁
          ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ◁ ((((s₂ ≫ s₃ ≫ s₄ ≫ w₁) ≫ (w₂ ≫ c₈)) ◁ (ξ₁) ≫ (H.hom ▷ (w₂ ≫ c₈)) ▷ (zd ≫ ai)) ▷ R))
          ⊗≫ (s₁ ≫ p₂ ≫ w₂) ◁ (ξ₂ ▷ (ai ≫ R)) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz
          ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂
          ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ◁ (((H.hom ▷ w₂) ▷ (c₈ ≫ zd) ≫ ((p₂)
          ≫ w₂) ◁ (ξ₂)) ▷ (ai ≫ R))) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁
          ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄
          ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ◁ ((((s₂ ≫ s₃ ≫ s₄ ≫ w₁) ≫ w₂) ◁ (ξ₂)
          ≫ (H.hom ▷ w₂) ▷ (dz ≫ β₂)) ▷ (ai ≫ R))) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (w₂
          ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙
          (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ◁ ((H.hom ▷ (w₂ ≫ dz ≫ β₂)) ▷ (ai ≫ R) ≫ ((p₂) ≫ (w₂ ≫ dz ≫ β₂)) ◁ (Q))) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ s₁ ◁
          (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj
          ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ◁ (((s₂ ≫ s₃ ≫ s₄ ≫ w₁) ≫ (w₂ ≫ dz ≫ β₂)) ◁ (Q) ≫ (H.hom ▷ (w₂ ≫ dz ≫ β₂)) ▷ (zg ≫ aj ≫ bE))) ⊗≫ (s₁ ≫ p₂ ≫ w₂ ≫ dz) ◁ (νa ▷
          (aj ≫ bE)) ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁
          (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ◁ (((H.hom ▷ (w₂ ≫ dz)) ▷ (β₂ ≫ zg) ≫ ((p₂) ≫ (w₂ ≫ dz)) ◁ (νa)) ▷ (aj ≫ bE)))
          ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁
          ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ◁ ((((s₂ ≫ s₃ ≫ s₄ ≫ w₁) ≫ (w₂ ≫ dz)) ◁ (νa) ≫ (H.hom ▷ (w₂ ≫ dz)) ▷ (gz ≫ β₁)) ▷
          (aj ≫ bE))) ⊗≫ s₁ ◁ (H.inv ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁
          (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ◁ ((H.hom ≫ H.inv) ▷
          (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE))
          ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ◁ (𝟙 (s₂ ≫ s₃ ≫ s₄
          ≫ w₁) ▷ (w₂ ≫ dz ≫ gz ≫ β₁ ≫ aj ≫ bE))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj
          ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁ ▷ R) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai
          ≫ R)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ Q ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁
          (p₈ ▷ (β₁ ≫ aj ≫ bE)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) := by bicategory

/-- The pasting of region BR-FRONT on abstract letters. In the words of (Σ): `s₁ … s₁₁` the source word `w_S` (`SS` its sixth to eighth
factors), `φ₁` the cell of `b` at `(U_{Ez}, φ)`; `Af` (strands `Z' Z X' Bx Y`), `Tp` (the cell that carries `a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y)` back across
the braiding of `Z'`), `H` (`pentRev Bz Bx Y Z'` and a zigzag), `G` (in front of the first braiding) the four blocks of the frame iso `F` after
`φ₁`; `ξ₁ = pentagonCell Z' Z D Y`, `ξ₂` the cell of `b` at `(a_{Z,D,Y}, U_{Z'})` inverted; `Q`, `νa` the unit constraint and the pseudonaturality
cells of the source word of the core at `g`; `G⁻¹`, `p₈ = π(Z,X',Bx,Y) ⊗ U_{Z'}`, `H⁻¹`, `ε₁` the pre cell; `L₂ = pentagonCell Z' Z X' V` (R0⁻¹), `L₃` the
cell of `b` at `(a_{Z,X',V}, U_{Z'})` inverted (R1⁻¹). Given the face window (`hFW`) and prism 1 (`hPr`), the left side (frame) is the right
side (route). Proof: `G`, `G⁻¹` and `H`, `H⁻¹` cancel (`swapsResidue_tetraMid_botRight_frontCancel_pasting`, under the whiskering by the tail
`pφ ⊙ s₁₁`); `ξ₁` and `Q` pass `Tp` (exchanges); `hFW`; `hPr`. -/
theorem swapsResidue_tetraMid_botRight_front_pasting
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ o₁₃ o₁₄ o₁₅ o₁₆ o₁₇ o₁₈ o₁₉ o₂₀ : C}
    {s₁ : o₁ ⟶ o₂} {s₂ : o₂ ⟶ o₃} {s₃ : o₃ ⟶ o₄} {s₄ : o₄ ⟶ o₅} {s₅ : o₅ ⟶ o₆} {SS : o₆ ⟶ o₇} {s₉ : o₇ ⟶ o₈} {s₁₀ : o₈ ⟶ o₉} {s₁₁ : o₉ ⟶ o₁₀} {bE : o₇ ⟶ o₁₁}
          {pφ : o₁₁ ⟶ o₉} {u₁ : o₆ ⟶ o₁₂} {u₅ : o₁₂ ⟶ o₁₃} {N : o₁₃ ⟶ o₁₄} {R : o₁₄ ⟶ o₁₁} {w₁ : o₅ ⟶ o₁₅} {w₂ : o₁₅ ⟶ o₁₆} {c₈ : o₁₆ ⟶ o₁₃} {p₂ : o₂ ⟶ o₁₅}
          {CC : o₁ ⟶ o₁₆} {zd : o₁₃ ⟶ o₁₇} {ai : o₁₇ ⟶ o₁₄} {dz : o₁₆ ⟶ o₁₈} {β₂ : o₁₈ ⟶ o₁₇} {zg : o₁₇ ⟶ o₁₉} {aj : o₁₉ ⟶ o₇} {gz : o₁₈ ⟶ o₂₀}
          {β₁ : o₂₀ ⟶ o₁₉} {wp : o₁₅ ⟶ o₅} {xz : o₅ ⟶ o₂₀} {zx : o₆ ⟶ o₁₉} {u₂ : o₁₂ ⟶ o₆}
    (φ₁ : s₉ ≫ s₁₀ ⟶ bE ≫ pφ) (Af : SS ≫ bE ⟶ u₁ ≫ u₅ ≫ N ≫ R) (Tp : s₅ ≫ u₁ ≫ u₅ ⟶ w₁ ≫ w₂ ≫ c₈) (H : s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≅ p₂) (G : s₁ ≫ p₂ ≫ w₂ ≅ CC)
          (ξ₁ : N ⟶ zd ≫ ai) (ξ₂ : c₈ ≫ zd ⟶ dz ≫ β₂) (Q : ai ≫ R ⟶ zg ≫ aj ≫ bE) (νa : β₂ ≫ zg ⟶ gz ≫ β₁) (p₈ : w₂ ≫ dz ≫ gz ⟶ wp ≫ xz) (ε₁ : w₁
          ≫ wp ⟶ 𝟙 o₅) (L₂ : SS ⟶ zx ≫ aj) (L₃ : s₅ ≫ zx ⟶ xz ≫ β₁) (υ : 𝟙 o₆ ⟶ u₁ ≫ u₂) (πL : u₂ ≫ zx ⟶ u₅ ≫ zd ≫ zg)
    (hFW : 𝟙 (SS ≫ bE) ⊗≫ Af ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ R) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ Q ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) = 𝟙 (SS ≫ bE) ⊗≫ L₂ ▷ bE ⊗≫ υ ▷ (zx
          ≫ aj ≫ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE))
    (hPr : 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ Tp ▷ (zd ≫ zg) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷
          (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) = 𝟙 (s₅ ≫ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁)) :
    𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷ (N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁) ⊗≫
          (CC ≫ c₈) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ CC ◁ (ξ₂ ▷ (ai ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ (Q ▷ (pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE
          ≫ pφ ≫ s₁₁)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁
          ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)
          =
      𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (L₂ ▷ (bE ≫ pφ
            ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (L₃ ▷ (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by
  calc 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
        ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷ (N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁) ⊗≫
        (CC ≫ c₈) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ CC ◁ (ξ₂ ▷ (ai ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ (Q ▷ (pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ
        ≫ s₁₁)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.inv ▷ (wp ≫ xz ≫ β₁ ≫ aj
        ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)
      = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
            ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷ (N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.hom ▷ (w₂ ≫ c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ G.hom ▷ (c₈ ≫ N ≫ R ≫ pφ ≫ s₁₁)
            ⊗≫ (CC ≫ c₈) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ CC ◁ (ξ₂ ▷ (ai ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz ≫ β₂) ◁ (Q ▷ (pφ ≫ s₁₁)) ⊗≫ (CC ≫ dz) ◁ (νa ▷ (aj
            ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ G.inv ▷ (dz ≫ gz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) ⊗≫ (s₁ ≫ p₂) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ s₁ ◁ (H.inv ▷ (wp
            ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj
            ≫ bE ≫ pφ ≫ s₁₁) := rfl
    _ = _ := by bicategory
    _ = _ := congrArg (fun (t : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ c₈ ≫ N ≫ R ⟶ s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE) => 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS
          ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁
          (Tp ▷ (N ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ t ▷ (pφ ≫ s₁₁) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁))
          (swapsResidue_tetraMid_botRight_frontCancel_pasting H G ξ₁ ξ₂ Q νa p₈ ε₁)
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (((Tp) ▷ (N) ≫ (w₁ ≫ w₂ ≫ c₈) ◁ (ξ₁)) ▷ (R ≫ pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai ≫ R ≫ pφ
          ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ (Q ▷ (pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂
          ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (((s₅ ≫ u₁ ≫ u₅) ◁ (ξ₁) ≫ (Tp) ▷ (zd ≫ ai)) ▷ (R ≫ pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (ai ≫ R
          ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz ≫ β₂) ◁ (Q ▷ (pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂
          ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ u₁ ≫ u₅) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷ (zd ≫ ai ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃
          ≫ s₄ ≫ w₁ ≫ w₂) ◁ (((ξ₂) ▷ (ai ≫ R) ≫ (dz ≫ β₂) ◁ (Q)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂
          ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ u₁ ≫ u₅) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷ (zd ≫ ai ≫ R ≫ pφ ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃
          ≫ s₄ ≫ w₁ ≫ w₂) ◁ (((c₈ ≫ zd) ◁ (Q) ≫ (ξ₂) ▷ (zg ≫ aj ≫ bE)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ
          ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙
          (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ u₁ ≫ u₅) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (((Tp ▷ zd) ▷ (ai ≫ R) ≫ ((w₁ ≫ w₂ ≫ c₈) ≫ zd) ◁
          (Q)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁ (νa ▷
          (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj ≫ bE ≫ pφ
          ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (Af ▷ (pφ ≫ s₁₁))
          ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ u₁ ≫ u₅) ◁ (ξ₁ ▷ (R ≫ pφ ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ ((((s₅ ≫ u₁ ≫ u₅) ≫ zd) ◁ (Q) ≫ (Tp ▷ zd) ▷ (zg
          ≫ aj ≫ bE)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁
          (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj
          ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by rw [← whisker_exchange]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ ((𝟙 (SS ≫ bE)
          ⊗≫ Af ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ R) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ Q ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (Tp ▷
          (zd ≫ zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂ ≫ dz) ◁
          (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁ ≫ aj
          ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ ((𝟙 (SS ≫ bE)
          ⊗≫ L₂ ▷ bE ⊗≫ υ ▷ (zx ≫ aj ≫ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ▷ (pφ ≫ s₁₁))) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁
          (Tp ▷ (zd ≫ zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂) ◁ (ξ₂ ▷ (zg ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁ ≫ w₂
          ≫ dz) ◁ (νa ▷ (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ w₁) ◁ (p₈ ▷ (β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (ε₁ ▷ (xz ≫ β₁
          ≫ aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by rw [hFW]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (L₂ ▷ (bE ≫ pφ
          ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ ((𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ Tp ▷ (zd ≫ zg) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂
          ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁)) ▷ (aj ≫ bE ≫ pφ ≫ s₁₁))) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ
          ≫ s₁₁) := by bicategory
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (L₂ ▷ (bE ≫ pφ
          ≫ s₁₁)) ⊗≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ ((𝟙 (s₅ ≫ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁)) ▷ (aj ≫ bE ≫ pφ ≫ s₁₁))) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE
          ≫ pφ ≫ s₁₁) := by rw [hPr]
    _ = 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS ≫ s₉ ≫ s₁₀ ≫ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ SS) ◁ (φ₁ ▷ s₁₁) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ◁ (L₂ ▷ (bE ≫ pφ
          ≫ s₁₁)) ⊗≫ (s₁ ≫ s₂ ≫ s₃ ≫ s₄) ◁ (L₃ ▷ (aj ≫ bE ≫ pφ ≫ s₁₁)) ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ xz ≫ β₁ ≫ aj ≫ bE ≫ pφ ≫ s₁₁) := by bicategory

end Cattrace.BraidedMonoidalBicategory
