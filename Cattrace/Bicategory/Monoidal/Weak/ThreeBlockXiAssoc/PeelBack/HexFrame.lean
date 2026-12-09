import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Junction PEEL-BACK of brick TΞ, part `HexFrame`: the frame of the square (x3) on abstract letters

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
In ANY bicategory: a word `P ⊙ H ⊙ Q` whose middle letter `H` is framed by two inserted pairs (`ηF : 𝟙 ⟶ x ⊙ x'` in front, `ηK : 𝟙 ⟶ y ⊙ y'`
behind), opened by a cell `m` on the framed letter `x' ⊙ H ⊙ y`, and then worked on in front (`β` on `P ⊙ x`) and behind (`γ` on `g ⊙ y' ⊙ Q`).
If the openings `mL`, `mR` of two middle letters `Hs`, `Ht` differ by a cell `σ : Hs ⟶ Ht` before and a cell `τ : T ⟶ T'` on the opened middle
letters after (`mL ≫ τ ▷ g = x' ◁ σ ▷ y ≫ mR`), then so do the two framed composites. Proof: four interchanges (`whisker_exchange`: `τ` past `γ`
and `β`, `σ` past `ηK` and `ηF`) and the hypothesis. The letters are variables, so every coherence step is on a short word; the junction
(`…PeelBack.SquareHex`) instantiates it at the blocks of its eighteen-letter words by one framing coherence step per side. The mirror junction
PEEL-FRONT has the same shape.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section

variable {C : Type u} [Bicategory.{w, v} C] {a b b₁ c c₁ d e : C}
    {P : a ⟶ b} {x : b ⟶ b₁} {x' : b₁ ⟶ b} {Hs Ht : b ⟶ c} {y : c ⟶ c₁} {y' : c₁ ⟶ c} {Q : c ⟶ d}
    {T T' : b₁ ⟶ e} {g : e ⟶ c₁} {F' : a ⟶ b₁} {G' : e ⟶ d}

/-- The left route of `xiPeel_hex_frame`: `σ` on the middle letter, the two insertions, the opening `mR`, the front cell `β`, the back cell `γ`. -/
def xiPeelHexL (σ : Hs ⟶ Ht) (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mR : x' ≫ Ht ≫ y ⟶ T' ≫ g) (β : P ≫ x ⟶ F')
    (γ : g ≫ y' ≫ Q ⟶ G') : P ≫ Hs ≫ Q ⟶ F' ≫ T' ≫ G' :=
  P ◁ σ ▷ Q ≫
    (𝟙 _ ⊗≫ P ◁ ηF ▷ (Ht ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫ β ▷ (T' ≫ g ≫ y' ≫ Q) ⊗≫
      (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G'))

/-- The right route of `xiPeel_hex_frame`: the two insertions, the opening `mL`, the front cell `β`, the back cell `γ`, then `τ` on the opened
middle letters. -/
def xiPeelHexR (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mL : x' ≫ Hs ≫ y ⟶ T ≫ g) (τ : T ⟶ T') (β : P ≫ x ⟶ F')
    (γ : g ≫ y' ≫ Q ⟶ G') : P ≫ Hs ≫ Q ⟶ F' ≫ T' ≫ G' :=
  𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ g ≫ y' ≫ Q) ⊗≫
    (F' ≫ T) ◁ γ ⊗≫ F' ◁ τ ▷ G' ⊗≫ 𝟙 (F' ≫ T' ≫ G')

/-- **Frame of the square (x3) of the junctions of brick TΞ, on abstract letters** (see the module docstring). -/
theorem xiPeel_hex_frame (σ : Hs ⟶ Ht) (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mL : x' ≫ Hs ≫ y ⟶ T ≫ g)
    (mR : x' ≫ Ht ≫ y ⟶ T' ≫ g) (τ : T ⟶ T') (β : P ≫ x ⟶ F') (γ : g ≫ y' ≫ Q ⟶ G')
    (h : mL ≫ τ ▷ g = x' ◁ σ ▷ y ≫ mR) :
    xiPeelHexL σ ηF ηK mR β γ = xiPeelHexR ηF ηK mL τ β γ := by
  unfold xiPeelHexL xiPeelHexR
  have ex1 := whisker_exchange τ γ
  have ex2 := whisker_exchange β (τ ▷ (g ≫ y' ≫ Q))
  have ex4 := whisker_exchange σ (ηK ▷ Q)
  have ex5 := whisker_exchange ηF (σ ▷ Q)
  symm
  calc
    𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ g ≫ y' ≫ Q) ⊗≫
        (F' ≫ T) ◁ γ ⊗≫ F' ◁ τ ▷ G' ⊗≫ 𝟙 (F' ≫ T' ≫ G')
        = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ g ≫ y' ≫ Q) ⊗≫
            F' ◁ (T ◁ γ ≫ τ ▷ G') ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫
          (β ▷ (T ≫ g ≫ y' ≫ Q) ≫ F' ◁ (τ ▷ (g ≫ y' ≫ Q))) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ (mL ≫ τ ▷ g) ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ g ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [← ex2]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x') ◁ (Hs ◁ (ηK ▷ Q) ≫ σ ▷ ((y ≫ y') ≫ Q)) ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ g ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (ηF ▷ (Hs ≫ Q) ≫ (x ≫ x') ◁ (σ ▷ Q)) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ g ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [ex4]; bicategory
    _ = P ◁ σ ▷ Q ≫
          (𝟙 _ ⊗≫ P ◁ ηF ▷ (Ht ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫ β ▷ (T' ≫ g ≫ y' ≫ Q) ⊗≫
            (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G')) := by
      rw [← ex5]; bicategory

end

end Cattrace
