import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The residue (Σ), middle tetrahedron T3: the pastings of region TOP on abstract letters

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §10, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

A statement about pastings in an arbitrary bicategory, with the 1-cells of (Σ) replaced by letters, so that every exchange of two
2-cells is stated on the two cells alone and no coherence step sees a word of (Σ): `swapsResidue_tetraMid_top_pasting` — the right
link's route from its `Ξ` on is the upper route of the associativity square, the frame shift and the left link's route from its `Ξ` on.

The proof is generated (`gen_top_pasting.py`, `absgen.py` in the sandbox of the hand): each step regroups the composite so that two
cells at disjoint places, or the left side of a hypothesis, stand alone (`bicategory`), then rewrites (`whisker_exchange`, the
hypothesis, `Iso.inv_hom_id`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

/-- The front part of the pasting of region TOP on abstract letters: between the pseudonaturality cell of `b` and the tail, the upper
route's unit `η`, `Ξ₂⁻¹`, the frame shift (`Φ'`, the counit `ε`, `τw`), `Ξ₂` and `ψ⁻¹` are `τw` and the front cell `Φ = Φ' ; ψ⁻¹`. Proof: `τw`,
`ε`, `Φ'` pass `Ξ₂` (exchanges), `Ξ₂⁻¹ ; Ξ₂ = 1`, `η` passes `Φ'` (exchange), the triangle identity of `(η, ε)`, `τw` passes `ψ⁻¹` and `Φ`
(exchanges). -/
theorem swapsResidue_tetraMid_top_front_pasting {C : Type u} [Bicategory.{w, v} C] {s p₂ q₂ p₃ r₃ e : C}
    {G : s ⟶ p₂} {β₂ : p₂ ⟶ q₂} {c : p₂ ⟶ p₃} {c' : p₃ ⟶ p₂} {r : s ⟶ p₃} {m : s ⟶ p₂} {σ₂ : p₃ ⟶ r₃} {k : q₂ ⟶ r₃}
    {Lw Nw : r₃ ⟶ e}
    (η : 𝟙 p₂ ⟶ c ≫ c') (Ξ₂ : σ₂ ≅ c' ≫ β₂ ≫ k) (Φ' : G ⟶ r ≫ c') (ε : c' ≫ c ⟶ 𝟙 p₃) (τw : Lw ⟶ Nw) (ψi : r ≫ c' ⟶ m) (Φ : G ⟶ m)
    (hΦ : 𝟙 (G) ⊗≫ Φ' ⊗≫ ψi ⊗≫ 𝟙 (m) = 𝟙 (G) ⊗≫ Φ ⊗≫ 𝟙 (m))
    (htri : 𝟙 (c') ⊗≫ c' ◁ η ⊗≫ ε ▷ c' ⊗≫ 𝟙 (c') = 𝟙 (c')) :
    𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ Lw)) ⊗≫ (r ≫ σ₂) ◁ τw ⊗≫ r ◁ (Ξ₂.hom ▷ Nw)
          ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) =
      𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ (G ≫ β₂ ≫ k) ◁ τw ⊗≫ Φ ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by
  calc 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ Lw)) ⊗≫ (r ≫ σ₂) ◁ τw ⊗≫ r ◁ (Ξ₂.hom ▷ Nw)
        ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw)
      = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ Lw)) ⊗≫ (r ≫ σ₂) ◁ τw ⊗≫ r ◁ (Ξ₂.hom ▷ Nw)
            ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := rfl
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ Lw)) ⊗≫ (r ◁ ((σ₂) ◁ (τw)
          ≫ (Ξ₂.hom) ▷ (Nw))) ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ Lw)) ⊗≫ (r ◁ ((Ξ₂.hom) ▷ (Lw)
          ≫ (c' ≫ β₂ ≫ k) ◁ (τw))) ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ (r ◁ (((ε) ▷ (σ₂) ≫ (𝟙 p₃) ◁ (Ξ₂.hom)) ▷ Lw))
          ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ Lw) ⊗≫ (r ◁ (((c' ≫ c) ◁ (Ξ₂.hom) ≫ (ε) ▷ (c'
          ≫ β₂ ≫ k)) ▷ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [← whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ ((((Φ' ▷ c) ▷ (σ₂) ≫ ((r ≫ c') ≫ c) ◁ (Ξ₂.hom)) ▷ Lw)) ⊗≫ r ◁ (ε ▷ (c'
          ≫ β₂ ≫ k ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (G ≫ c) ◁ (Ξ₂.inv ▷ Lw) ⊗≫ (((((G) ≫ c) ◁ (Ξ₂.hom) ≫ (Φ' ▷ c) ▷ (c' ≫ β₂ ≫ k)) ▷ Lw)) ⊗≫ r ◁ (ε ▷ (c'
          ≫ β₂ ≫ k ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [← whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ ((G ≫ c) ◁ ((Ξ₂.inv ≫ Ξ₂.hom) ▷ Lw)) ⊗≫ Φ' ▷ (c ≫ c' ≫ β₂ ≫ k ≫ Lw) ⊗≫ r ◁ (ε ▷ (c' ≫ β₂
          ≫ k ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ G ◁ (η ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ ((G ≫ c) ◁ (𝟙 (c' ≫ β₂ ≫ k) ▷ Lw)) ⊗≫ Φ' ▷ (c ≫ c' ≫ β₂ ≫ k ≫ Lw) ⊗≫ r ◁ (ε ▷ (c' ≫ β₂ ≫ k
          ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ ((((G) ◁ (η) ≫ (Φ') ▷ (c ≫ c')) ▷ (β₂ ≫ k ≫ Lw))) ⊗≫ r ◁ (ε ▷ (c' ≫ β₂ ≫ k ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂
          ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ ((((Φ') ▷ (𝟙 p₂) ≫ (r ≫ c') ◁ (η)) ▷ (β₂ ≫ k ≫ Lw))) ⊗≫ r ◁ (ε ▷ (c' ≫ β₂ ≫ k ≫ Lw)) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂
          ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ Φ' ▷ (β₂ ≫ k ≫ Lw) ⊗≫ (r ◁ ((𝟙 (c') ⊗≫ c' ◁ η ⊗≫ ε ▷ c' ⊗≫ 𝟙 (c')) ▷ (β₂ ≫ k ≫ Lw))) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂
          ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ Φ' ▷ (β₂ ≫ k ≫ Lw) ⊗≫ (r ◁ ((𝟙 (c')) ▷ (β₂ ≫ k ≫ Lw))) ⊗≫ (r ≫ c' ≫ β₂ ≫ k) ◁ τw ⊗≫ ψi ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂
          ≫ k ≫ Nw) := by rw [htri]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ Φ' ▷ (β₂ ≫ k ≫ Lw) ⊗≫ ((((r ≫ c') ≫ (β₂ ≫ k)) ◁ (τw) ≫ (ψi ▷ (β₂ ≫ k)) ▷ (Nw))) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ Φ' ▷ (β₂ ≫ k ≫ Lw) ⊗≫ (((ψi ▷ (β₂ ≫ k)) ▷ (Lw) ≫ ((m) ≫ (β₂ ≫ k)) ◁ (τw))) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ ((𝟙 (G) ⊗≫ Φ' ⊗≫ ψi ⊗≫ 𝟙 (m)) ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (m ≫ β₂ ≫ k) ◁ τw ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ ((𝟙 (G) ⊗≫ Φ ⊗≫ 𝟙 (m)) ▷ (β₂ ≫ k ≫ Lw)) ⊗≫ (m ≫ β₂ ≫ k) ◁ τw ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [hΦ]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ (((Φ ▷ (β₂ ≫ k)) ▷ (Lw) ≫ ((m) ≫ (β₂ ≫ k)) ◁ (τw))) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ ((((G) ≫ (β₂ ≫ k)) ◁ (τw) ≫ (Φ ▷ (β₂ ≫ k)) ▷ (Nw))) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by rw [← whisker_exchange]
    _ = 𝟙 (G ≫ β₂ ≫ k ≫ Lw) ⊗≫ (G ≫ β₂ ≫ k) ◁ τw ⊗≫ Φ ▷ (β₂ ≫ k ≫ Nw) ⊗≫ 𝟙 (m ≫ β₂ ≫ k ≫ Nw) := by bicategory

/-- The pasting of region TOP of the middle tetrahedron on abstract letters. In the words of (Σ): `F₁ ≫ F₂ ≫ F₃` is the front of the frame,
`σ₁` the source and `u ≫ β₁ ≫ vv` the target of `Ξ₁ = Ξ_{D,Y,Ez}`, `σ₂` the source and `c' ≫ β₂ ≫ k` the target of `Ξ₂ = Ξ_{D,By,Z}`, `ta ≫ T₁ ≫ T₂`
the tail of the frame, `ν` the pseudonaturality cell of `b`, `υ`, `η`, `ε`, `εw` units and counits of associators, `π` the reversed
pentagonator, `pc`, `ψ` pentagon cells, `Φ` the front cell of the right link, `Θt` its tail shift, `Φ'`, `τ` the two halves of the frame
shift, `lam` the tail of the left link. The right link's route from `Ξ₁` on (left side) is the upper route of the associativity square, the
frame shift, `Ξ₂`, `ψ⁻¹` and the tail (right side), given the front cell `Φ = Φ' ; ψ⁻¹` (`hΦ`), the tail shift `Θt = pc⁻¹ ; τ` (`hΘ`), the
triangle identity of `(η, ε)` (`htri`) and the mate relation of `π` and `pc` (`hmate`). Proof: both sides are brought to one form — the
left by two exchanges, `hΘ` and `hmate`; the right by `swapsResidue_tetraMid_top_front_pasting` and one exchange. -/
theorem swapsResidue_tetraMid_top_pasting {C : Type u} [Bicategory.{w, v} C] {s t₁ t₂ p₁ q₁ p₂ q₂ p₃ r₃ t₃ t₄ o₁ o₂ o₃ o₄ o₅ o₆ e : C}
    {F₁ : s ⟶ o₁} {F₂ : o₁ ⟶ o₂} {F₃ : o₂ ⟶ t₁} {σ₁ : t₁ ⟶ t₂} {u : t₁ ⟶ p₁} {β₁ : p₁ ⟶ q₁} {vv : q₁ ⟶ t₂} {g : p₁ ⟶ p₂}
    {β₂ : p₂ ⟶ q₂} {h : q₁ ⟶ q₂} {h' : q₂ ⟶ q₁} {c : p₂ ⟶ p₃} {c' : p₃ ⟶ p₂} {r : s ⟶ p₃} {m : s ⟶ p₂} {σ₂ : p₃ ⟶ r₃}
    {k : q₂ ⟶ r₃} {l : r₃ ⟶ t₄} {ww : t₂ ⟶ t₄} {w' : t₄ ⟶ t₂} {ta : t₂ ⟶ t₃} {n₁ : r₃ ⟶ o₃} {n₂ : o₃ ⟶ o₄} {n₃ : o₄ ⟶ o₅}
    {n₄ : o₅ ⟶ t₃} {T₁ : t₃ ⟶ o₆} {T₂ : o₆ ⟶ e} {mt : q₂ ⟶ e}
    (Ξ₁h : σ₁ ⟶ u ≫ β₁ ≫ vv) (υ : 𝟙 q₁ ⟶ h ≫ h') (νi : β₁ ≫ h ⟶ g ≫ β₂) (Φ : F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ⟶ m)
    (Θt : h' ≫ vv ≫ ta ⟶ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄) (lam : k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂ ⟶ mt)
    (εwi : 𝟙 t₂ ⟶ ww ≫ w') (πi : vv ≫ ww ⟶ h ≫ k ≫ l) (η : 𝟙 p₂ ⟶ c ≫ c') (Ξ₂ : σ₂ ≅ c' ≫ β₂ ≫ k)
    (Φ' : F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ⟶ r ≫ c') (ε : c' ≫ c ⟶ 𝟙 p₃) (τ : l ≫ w' ≫ ta ⟶ n₁ ≫ n₂ ≫ n₃ ≫ n₄) (ψi : r ≫ c' ⟶ m)
    (pci : h' ≫ vv ⟶ k ≫ l ≫ w')
    (hΦ : 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ⊗≫ Φ' ⊗≫ ψi ⊗≫ 𝟙 (m) = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ⊗≫ Φ ⊗≫ 𝟙 (m))
    (hΘ : 𝟙 (h' ≫ vv ≫ ta) ⊗≫ Θt ⊗≫ 𝟙 (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄) = 𝟙 (h' ≫ vv ≫ ta) ⊗≫ pci ▷ ta ⊗≫ k ◁ τ ⊗≫ 𝟙 (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄))
    (htri : 𝟙 (c') ⊗≫ c' ◁ η ⊗≫ ε ▷ c' ⊗≫ 𝟙 (c') = 𝟙 (c'))
    (hmate : 𝟙 (vv) ⊗≫ υ ▷ vv ⊗≫ h ◁ pci ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w') = 𝟙 (vv) ⊗≫ vv ◁ εwi ⊗≫ πi ▷ w' ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w')) :
    𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
          ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ h' ≫ vv ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ (Θt ▷ (T₁ ≫ T₂)) ⊗≫ (m ≫ β₂) ◁ lam
          ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
            ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ◁ (η ▷ (β₂
            ≫ k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ≫ c) ◁ (Ξ₂.inv ▷ (l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)
            ⊗≫ r ◁ (ε ▷ (σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (r ≫ σ₂) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ r ◁ (Ξ₂.hom ▷ (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ ψi ▷ (β₂ ≫ k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by
  have hL : 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
        ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ h' ≫ vv ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ (Θt ▷ (T₁ ≫ T₂)) ⊗≫ (m ≫ β₂) ◁ lam
        ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
            ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by
    calc 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
          ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ h' ≫ vv ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ (Θt ▷ (T₁ ≫ T₂)) ⊗≫ (m ≫ β₂) ◁ lam
          ⊗≫ 𝟙 (m ≫ β₂ ≫ mt)
        = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
              ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ h' ≫ vv ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ (Θt ▷ (T₁ ≫ T₂)) ⊗≫ (m ≫ β₂) ◁ lam
              ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := rfl
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ ((((Φ ▷ β₂) ▷ (h' ≫ vv ≫ ta) ≫ ((m) ≫ β₂) ◁ (Θt)) ▷ (T₁ ≫ T₂))) ⊗≫ (m ≫ β₂) ◁ lam
            ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (h' ≫ vv ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (((((F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ≫ β₂) ◁ (Θt) ≫ (Φ ▷ β₂) ▷ (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄)) ▷ (T₁
            ≫ T₂))) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by rw [← whisker_exchange]
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (((νi) ▷ (h' ≫ vv ≫ ta) ≫ (g ≫ β₂) ◁ (Θt)) ▷ (T₁ ≫ T₂))) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m
            ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (((β₁ ≫ h) ◁ (Θt) ≫ (νi) ▷ (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄)) ▷ (T₁ ≫ T₂))) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)
            ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by rw [← whisker_exchange]
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h) ◁ ((𝟙 (h' ≫ vv ≫ ta) ⊗≫ Θt ⊗≫ 𝟙 (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄)) ▷ (T₁ ≫ T₂))) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (υ ▷ (vv ≫ ta ≫ T₁ ≫ T₂))
            ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h) ◁ ((𝟙 (h' ≫ vv ≫ ta) ⊗≫ pci ▷ ta ⊗≫ k ◁ τ ⊗≫ 𝟙 (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄)) ▷ (T₁ ≫ T₂))) ⊗≫ (F₁ ≫ F₂ ≫ F₃
            ≫ u) ◁ (νi ▷ (k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by rw [hΘ]
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ ((𝟙 (vv) ⊗≫ υ ▷ vv ⊗≫ h ◁ pci
            ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w')) ▷ (ta ≫ T₁ ≫ T₂))) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ n₁ ≫ n₂
            ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ ((𝟙 (vv) ⊗≫ vv ◁ εwi ⊗≫ πi ▷ w'
            ⊗≫ 𝟙 (h ≫ k ≫ l ≫ w')) ▷ (ta ≫ T₁ ≫ T₂))) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ n₁ ≫ n₂
            ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by rw [hmate]
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
  have hR : 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
        ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ◁ (η ▷ (β₂
        ≫ k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ≫ c) ◁ (Ξ₂.inv ▷ (l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)
        ⊗≫ r ◁ (ε ▷ (σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (r ≫ σ₂) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ r ◁ (Ξ₂.hom ▷ (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ ψi ▷ (β₂ ≫ k ≫ n₁
        ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
            ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by
    calc 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
          ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u
          ≫ g) ◁ (η ▷ (β₂ ≫ k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ≫ c) ◁ (Ξ₂.inv ▷ (l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ' ▷ (c ≫ σ₂ ≫ l ≫ w'
          ≫ ta ≫ T₁ ≫ T₂) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (r ≫ σ₂) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ r ◁ (Ξ₂.hom ▷ (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂))
          ⊗≫ ψi ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt)
        = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
              ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃
              ≫ u ≫ g) ◁ (η ▷ (β₂ ≫ k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g ≫ c) ◁ (Ξ₂.inv ▷ (l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ Φ' ▷ (c ≫ σ₂
              ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂) ⊗≫ r ◁ (ε ▷ (σ₂ ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (r ≫ σ₂) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ r ◁ (Ξ₂.hom ▷ (n₁ ≫ n₂ ≫ n₃ ≫ n₄
              ≫ T₁ ≫ T₂)) ⊗≫ ψi ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := rfl
      _ = _ := by bicategory
      _ = _ := congrArg (fun (t : (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ g) ≫ β₂ ≫ k ≫ (l ≫ w' ≫ ta) ≫ T₁ ≫ T₂ ⟶ m ≫ β₂ ≫ k ≫ (n₁ ≫ n₂ ≫ n₃ ≫ n₄) ≫ T₁ ≫ T₂) => 𝟙 (F₁
            ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁
            ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k ≫ l ≫ w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ t ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m
            ≫ β₂ ≫ mt)) (swapsResidue_tetraMid_top_front_pasting η Ξ₂ Φ' ε (τ ▷ (T₁ ≫ T₂)) ψi Φ (Eq.trans (by bicategory) (Eq.trans hΦ (by bicategory))) htri)
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (((νi ▷ k) ▷ (l ≫ w' ≫ ta) ≫ ((g ≫ β₂) ≫ k) ◁ (τ)) ▷ (T₁
            ≫ T₂))) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ ((F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ ((((β₁ ≫ h) ≫ k) ◁ (τ) ≫ (νi ▷ k) ▷ (n₁ ≫ n₂ ≫ n₃ ≫ n₄)) ▷ (T₁
            ≫ T₂))) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by rw [← whisker_exchange]
      _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ σ₁ ≫ ta ≫ T₁ ≫ T₂) ⊗≫ (F₁ ≫ F₂ ≫ F₃) ◁ (Ξ₁h ▷ (ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ vv) ◁ (εwi ▷ (ta ≫ T₁ ≫ T₂))
            ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁) ◁ (πi ▷ (w' ≫ ta ≫ T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u ≫ β₁ ≫ h ≫ k) ◁ (τ ▷ (T₁ ≫ T₂)) ⊗≫ (F₁ ≫ F₂ ≫ F₃ ≫ u) ◁ (νi ▷ (k
            ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂)) ⊗≫ Φ ▷ (β₂ ≫ k ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ T₁ ≫ T₂) ⊗≫ (m ≫ β₂) ◁ lam ⊗≫ 𝟙 (m ≫ β₂ ≫ mt) := by bicategory
  exact hL.trans hR.symm

end Cattrace.BraidedMonoidalBicategory
