import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Junction PEEL-FRONT of brick TΞ, part `HexFrame`: the frame of the square (x3) on abstract letters, front shape

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; G2 hand tx, 2026-12-02; the method and the
shape of the parts are those of G2 hand pb's PEEL-BACK, `…ThreeBlockXiAssoc.PeelBack.*`).
In ANY bicategory. The frame of pb's `xiPeel_hex_frame` (`…PeelBack.HexFrame`) with the opened middle letters at the END of the opened window:
a word `P ⊙ H ⊙ Q` whose middle letter `H` is framed by two inserted pairs (`ηF : 𝟙 ⟶ x ⊙ x'` in front, `ηK : 𝟙 ⟶ y ⊙ y'` behind) and opened by a
cell `m : x' ⊙ H ⊙ y ⟶ g ⊙ T`; then the front cell `β` works on `P ⊙ x ⊙ g` (it consumes the front part `g` of the opened window) and the back cell
`γ` on `y' ⊙ Q`. If the openings `mL`, `mR` of two middle letters `Hs`, `Ht` differ by `σ : Hs ⟶ Ht` before and `τ : T ⟶ T'` after
(`mL ≫ g ◁ τ = x' ◁ σ ▷ y ≫ mR`), then so do the two framed composites. Proof: four interchanges (`whisker_exchange`) and the hypothesis.
(In PEEL-BACK the letters under `− ⊗ D` come first in the opened window; in PEEL-FRONT the letters under `D ⊗ −` come last: the two frames are
mirror images, not instances of one another.)

`xiPeel_swap`: two cells on disjoint blocks `s`, `u` of a word `s ⊙ m ⊙ u` commute (one `whisker_exchange`, as an equation of two named routes).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section

variable {C : Type u} [Bicategory.{w, v} C] {a b b₁ c c₁ d e : C}
    {P : a ⟶ b} {x : b ⟶ b₁} {x' : b₁ ⟶ b} {Hs Ht : b ⟶ c} {y : c ⟶ c₁} {y' : c₁ ⟶ c} {Q : c ⟶ d}
    {g : b₁ ⟶ e} {T T' : e ⟶ c₁} {F' : a ⟶ e} {G' : c₁ ⟶ d}

/-- The left route of `xiPeel_hex_frame_front`: `σ` on the middle letter, the two insertions, the opening `mR`, the front cell `β`, the back cell `γ`. -/
def xiPeelHexFrontL (σ : Hs ⟶ Ht) (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mR : x' ≫ Ht ≫ y ⟶ g ≫ T') (β : P ≫ x ≫ g ⟶ F')
    (γ : y' ≫ Q ⟶ G') : P ≫ Hs ≫ Q ⟶ F' ≫ T' ≫ G' :=
  P ◁ σ ▷ Q ≫
    (𝟙 _ ⊗≫ P ◁ ηF ▷ (Ht ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫ β ▷ (T' ≫ y' ≫ Q) ⊗≫
      (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G'))

/-- The right route of `xiPeel_hex_frame_front`: the two insertions, the opening `mL`, the front cell `β`, the back cell `γ`, then `τ` on the
opened middle letters. -/
def xiPeelHexFrontR (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mL : x' ≫ Hs ≫ y ⟶ g ≫ T) (τ : T ⟶ T') (β : P ≫ x ≫ g ⟶ F')
    (γ : y' ≫ Q ⟶ G') : P ≫ Hs ≫ Q ⟶ F' ≫ T' ≫ G' :=
  𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ y' ≫ Q) ⊗≫
    (F' ≫ T) ◁ γ ⊗≫ F' ◁ τ ▷ G' ⊗≫ 𝟙 (F' ≫ T' ≫ G')

/-- **Frame of the square (x3) of the junction PEEL-FRONT of brick TΞ, on abstract letters** (see the module docstring). -/
theorem xiPeel_hex_frame_front (σ : Hs ⟶ Ht) (ηF : 𝟙 b ⟶ x ≫ x') (ηK : 𝟙 c ⟶ y ≫ y') (mL : x' ≫ Hs ≫ y ⟶ g ≫ T)
    (mR : x' ≫ Ht ≫ y ⟶ g ≫ T') (τ : T ⟶ T') (β : P ≫ x ≫ g ⟶ F') (γ : y' ≫ Q ⟶ G')
    (h : mL ≫ g ◁ τ = x' ◁ σ ▷ y ≫ mR) :
    xiPeelHexFrontL σ ηF ηK mR β γ = xiPeelHexFrontR ηF ηK mL τ β γ := by
  unfold xiPeelHexFrontL xiPeelHexFrontR
  have ex1 := whisker_exchange τ γ
  have ex2 := whisker_exchange β (τ ▷ (y' ≫ Q))
  have ex4 := whisker_exchange σ (ηK ▷ Q)
  have ex5 := whisker_exchange ηF (σ ▷ Q)
  symm
  calc
    𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ y' ≫ Q) ⊗≫
        (F' ≫ T) ◁ γ ⊗≫ F' ◁ τ ▷ G' ⊗≫ 𝟙 (F' ≫ T' ≫ G')
        = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫ β ▷ (T ≫ y' ≫ Q) ⊗≫
            F' ◁ (T ◁ γ ≫ τ ▷ G') ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mL ▷ (y' ≫ Q) ⊗≫
          (β ▷ (T ≫ y' ≫ Q) ≫ F' ◁ (τ ▷ (y' ≫ Q))) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Hs) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ (mL ≫ g ◁ τ) ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [← ex2]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ηF ▷ (Hs ≫ Q) ⊗≫ (P ≫ x ≫ x') ◁ (Hs ◁ (ηK ▷ Q) ≫ σ ▷ ((y ≫ y') ≫ Q)) ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (ηF ▷ (Hs ≫ Q) ≫ (x ≫ x') ◁ (σ ▷ Q)) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫
          β ▷ (T' ≫ y' ≫ Q) ⊗≫ (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G') := by
      rw [ex4]; bicategory
    _ = P ◁ σ ▷ Q ≫
          (𝟙 _ ⊗≫ P ◁ ηF ▷ (Ht ≫ Q) ⊗≫ (P ≫ x ≫ x' ≫ Ht) ◁ ηK ▷ Q ⊗≫ (P ≫ x) ◁ mR ▷ (y' ≫ Q) ⊗≫ β ▷ (T' ≫ y' ≫ Q) ⊗≫
            (F' ≫ T') ◁ γ ⊗≫ 𝟙 (F' ≫ T' ≫ G')) := by
      rw [← ex5]; bicategory

end

section

variable {C : Type u} [Bicategory.{w, v} C] {a b c d : C} {s t : a ⟶ b} {m : b ⟶ c} {u v : c ⟶ d}

/-- A cell `α` on the first block of `s ⊙ m ⊙ u`, then a cell `β` on the last block. -/
def xiPeelSwapL (α : s ⟶ t) (β : u ⟶ v) : s ≫ m ≫ u ⟶ t ≫ m ≫ v :=
  α ▷ (m ≫ u) ≫ t ◁ (m ◁ β)

/-- A cell `β` on the last block of `s ⊙ m ⊙ u`, then a cell `α` on the first block. -/
def xiPeelSwapR (α : s ⟶ t) (β : u ⟶ v) : s ≫ m ≫ u ⟶ t ≫ m ≫ v :=
  s ◁ (m ◁ β) ≫ α ▷ (m ≫ v)

/-- Two cells on disjoint blocks commute (the interchange law). -/
theorem xiPeel_swap (α : s ⟶ t) (β : u ⟶ v) : xiPeelSwapL (m := m) α β = xiPeelSwapR α β :=
  (whisker_exchange α (m ◁ β)).symm

end

end Cattrace
