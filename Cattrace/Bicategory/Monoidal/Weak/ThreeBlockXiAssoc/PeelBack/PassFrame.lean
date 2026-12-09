import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Junction PEEL-BACK of brick TΞ, part `PassFrame`: the frame of the square (x4) on abstract letters

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
In ANY bicategory: a word `A ⊙ m ⊙ r ⊙ t` in which the crossing `m` passes the letter `r` (`N : m ⊙ r ⟶ r' ⊙ n`), the letters `r`, `r'` are
opened (`ρ : r ⟶ i ⊙ w ⊙ j`, `ρ' : r' ⟶ i' ⊙ w' ⊙ j'`), and the opened words are worked on in front (`φn` on `m ⊙ i`, `φr` on `A ⊙ i'`) and
behind (`ψ : j' ⊙ n ≅ k ⊙ j`, `ω` on `j ⊙ t`). If the pass of the unopened letter is the pass of its opened middle letter
(`c : v ⊙ w ⟶ w' ⊙ k`) between the front cell `φn` and the back cell `ψ⁻¹` (the hypothesis: the modification axiom of the opening), then the two
framed composites agree up to `c`. Proof: three interchanges (`whisker_exchange`: `φr` past `ψ⁻¹` and `c`, `c` past `ω`), `ψ⁻¹ ≫ ψ = 𝟙`, and the
hypothesis. The letters are variables, so every coherence step is on a short word.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

/-- The hypothesis of `xiPeel_pass_frame` (the modification axiom of the opening, on the window `m ⊙ r`): the pass `N` of the unopened letter
followed by the opening `ρ'` is the opening `ρ`, the front cell `φn`, the pass `c` of the opened middle letter and the back cell `ψ⁻¹`. -/
def XiPeelPassCore {C : Type u₁} [Bicategory.{w₁, v₁} C] {o₁ o₂ o₃ o₄ o₅ o₆ p₅ p₆ : C}
    {m : o₁ ⟶ o₂} {r : o₂ ⟶ o₃} {r' : o₁ ⟶ o₄} {n : o₄ ⟶ o₃}
    {i : o₂ ⟶ o₅} {w : o₅ ⟶ o₆} {j : o₆ ⟶ o₃} {i' : o₁ ⟶ p₅} {w' : p₅ ⟶ p₆} {j' : p₆ ⟶ o₄} {v : p₅ ⟶ o₅} {k : p₆ ⟶ o₆}
    (N : m ≫ r ⟶ r' ≫ n) (ρ : r ⟶ i ≫ w ≫ j) (ρ' : r' ⟶ i' ≫ w' ≫ j') (φn : m ≫ i ⟶ i' ≫ v) (ψ : j' ≫ n ≅ k ≫ j)
    (c : v ≫ w ⟶ w' ≫ k) : Prop :=
  N ≫ ρ' ▷ n = 𝟙 _ ⊗≫ m ◁ ρ ⊗≫ φn ▷ (w ≫ j) ⊗≫ i' ◁ c ▷ j ⊗≫ (i' ≫ w') ◁ ψ.inv ⊗≫ 𝟙 ((i' ≫ w' ≫ j') ≫ n)

/-- **Frame of the square (x4) of the junctions of brick TΞ, on abstract letters** (see the module docstring). -/
theorem xiPeel_pass_frame {C : Type u₁} [Bicategory.{w₁, v₁} C] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₉ p₅ p₆ : C}
    {A : o₀ ⟶ o₁} {m : o₁ ⟶ o₂} {r : o₂ ⟶ o₃} {r' : o₁ ⟶ o₄} {n : o₄ ⟶ o₃} {t : o₃ ⟶ o₉}
    {i : o₂ ⟶ o₅} {w : o₅ ⟶ o₆} {j : o₆ ⟶ o₃} {i' : o₁ ⟶ p₅} {w' : p₅ ⟶ p₆} {j' : p₆ ⟶ o₄}
    {v : p₅ ⟶ o₅} {k : p₆ ⟶ o₆} {pre' : o₀ ⟶ p₅} {Gt : o₆ ⟶ o₉}
    (N : m ≫ r ⟶ r' ≫ n) (ρ : r ⟶ i ≫ w ≫ j) (ρ' : r' ⟶ i' ≫ w' ≫ j') (φn : m ≫ i ⟶ i' ≫ v) (φr : A ≫ i' ⟶ pre')
    (ψ : j' ≫ n ≅ k ≫ j) (ω : j ≫ t ⟶ Gt) (c : v ≫ w ⟶ w' ≫ k)
    (hcore : XiPeelPassCore N ρ ρ' φn ψ c) :
    A ◁ N ▷ t ≫
        (𝟙 _ ⊗≫ A ◁ ρ' ▷ (n ≫ t) ⊗≫ φr ▷ (w' ≫ j' ≫ n ≫ t) ⊗≫ (pre' ≫ w') ◁ ψ.hom ▷ t ⊗≫ (pre' ≫ w' ≫ k) ◁ ω ⊗≫
          𝟙 (pre' ≫ w' ≫ k ≫ Gt)) =
      𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ φr ▷ (v ≫ w ≫ j ≫ t) ⊗≫ (pre' ≫ v ≫ w) ◁ ω ⊗≫ pre' ◁ c ▷ Gt ⊗≫
        𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
  have h : N ≫ ρ' ▷ n = 𝟙 _ ⊗≫ m ◁ ρ ⊗≫ φn ▷ (w ≫ j) ⊗≫ i' ◁ c ▷ j ⊗≫ (i' ≫ w') ◁ ψ.inv ⊗≫ 𝟙 ((i' ≫ w' ≫ j') ≫ n) := hcore
  have exA := whisker_exchange φr (w' ◁ ψ.inv ▷ t)
  have exB := whisker_exchange φr (c ▷ (j ≫ t))
  have exC := whisker_exchange c ω
  calc
    A ◁ N ▷ t ≫
        (𝟙 _ ⊗≫ A ◁ ρ' ▷ (n ≫ t) ⊗≫ φr ▷ (w' ≫ j' ≫ n ≫ t) ⊗≫ (pre' ≫ w') ◁ ψ.hom ▷ t ⊗≫ (pre' ≫ w' ≫ k) ◁ ω ⊗≫
          𝟙 (pre' ≫ w' ≫ k ≫ Gt))
        = 𝟙 _ ⊗≫ A ◁ (N ≫ ρ' ▷ n) ▷ t ⊗≫ φr ▷ (w' ≫ j' ≫ n ≫ t) ⊗≫ (pre' ≫ w') ◁ ψ.hom ▷ t ⊗≫ (pre' ≫ w' ≫ k) ◁ ω ⊗≫
            𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ (A ≫ i') ◁ c ▷ (j ≫ t) ⊗≫
          ((A ≫ i') ◁ (w' ◁ ψ.inv ▷ t) ≫ φr ▷ (w' ≫ (j' ≫ n) ≫ t)) ⊗≫ (pre' ≫ w') ◁ ψ.hom ▷ t ⊗≫ (pre' ≫ w' ≫ k) ◁ ω ⊗≫
          𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ (A ≫ i') ◁ c ▷ (j ≫ t) ⊗≫ φr ▷ (w' ≫ (k ≫ j) ≫ t) ⊗≫
          (pre' ≫ w') ◁ (ψ.inv ≫ ψ.hom) ▷ t ⊗≫ (pre' ≫ w' ≫ k) ◁ ω ⊗≫ 𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
      rw [exA]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ ((A ≫ i') ◁ (c ▷ (j ≫ t)) ≫ φr ▷ ((w' ≫ k) ≫ (j ≫ t))) ⊗≫
          (pre' ≫ w' ≫ k) ◁ ω ⊗≫ 𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ φr ▷ ((v ≫ w) ≫ (j ≫ t)) ⊗≫
          pre' ◁ (c ▷ (j ≫ t) ≫ (w' ≫ k) ◁ ω) ⊗≫ 𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
      rw [exB]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ ρ ▷ t ⊗≫ A ◁ φn ▷ (w ≫ j ≫ t) ⊗≫ φr ▷ (v ≫ w ≫ j ≫ t) ⊗≫ (pre' ≫ v ≫ w) ◁ ω ⊗≫ pre' ◁ c ▷ Gt ⊗≫
          𝟙 (pre' ≫ w' ≫ k ≫ Gt) := by
      rw [← exC]; bicategory

end Cattrace
