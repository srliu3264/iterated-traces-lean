import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal

/-!
# The word-0 carry of the right identity's side B: the two orders of the nine disjoint moves

DRAFT (G1 worker, 2026-10-26). G4's bridge `g1eRBBr0` and G3's `gamma1SlotRBOpen` carry the opened events of the word
`Cc, E8, C7, C1, M, Eb, N, G2a, G2b, G1, C5, E6, Ed, P, C2, Ca` to their places in γ₁'s `C2` by the same nine moves in two
orders: `g1eRBBr0` moves `Ed`, `P`, `C2` past `E6` and `C5` (six moves on the letters 11-15) and then `G2a`, `G2b`, `G1` past `N`
(three moves on the letters 7-10); `gamma1SlotRBOpen` moves `N` first and then `Ed`, `P`, `C2` past `E6` and then past `C5`.
The moves of the two blocks act on disjoint letters, so the two orders agree by the interchange law: `open0_reorder`, stated
for abstract letters and cores in the distributed normal form (`whiskerLeft_comp`, `Category.assoc`) of the generated
cells after the six common letters are stripped, proved by `front_cell_comm_w<k>_r<n>` of `WalkNormal` (the three front
moves at depths 0, 1, 2 past the run of the six deeper moves, then the reorder of the deeper moves among themselves).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The two orders of the word-0 carry.** Letters `a, b, c, e` (the block `N, G2a, G2b, G1`, `a` an endomorphism), `u, v, w,
x, y, z` (the block `C5, E6, Ed, P, C2, Ca`); the moves `γ₁ : a ⊙ b ⟶ b ⊙ a₁`, `γ₂ : a₁ ⊙ c ⟶ c ⊙ a₂`, `γ₃ : a₂ ⊙ e ⟶ e ⊙ a₃`
(`N` past `G2a`, `G2b`, `G1`) and `κ₁ : v ⊙ w ⟶ w₁ ⊙ v₁` (`Ed` past `E6`), `κ₂ : u ⊙ w₁ ⟶ w₂ ⊙ u₁` (`Ed` past `C5`),
`κ₃ : v₁ ⊙ x ⟶ x₁ ⊙ v₂` (`P` past `E6`), `κ₄ : u₁ ⊙ x₁ ⟶ x₂ ⊙ u₂` (`P` past `C5`), `κ₅ : v₂ ⊙ y ⟶ y₁ ⊙ v₃` (`C2` past `E6`),
`κ₆ : u₂ ⊙ y₁ ⟶ y₂ ⊙ u₃` (`C2` past `C5`). The six `κ`-moves under `a ⊙ b ⊙ c ⊙ e` followed by the three `γ`-moves equal the
three `γ`-moves followed by the `κ`-moves in the order `κ₁ κ₃ κ₅ κ₂ κ₄ κ₆` under `b ⊙ c ⊙ e ⊙ a₃`, all in the distributed
normal form of the generated cells (the interchange law, `front_cell_comm_w<k>_r<n>`). -/
theorem open0_reorder {P₀ P₂ P₃ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ Q₂' Q₁' Q₃' Q₂'' Q₄' Q₃'' : C}
    {a : P₀ ⟶ P₀} {b : P₀ ⟶ P₂} {a₁ : P₂ ⟶ P₂} {c : P₂ ⟶ P₃} {a₂ : P₃ ⟶ P₃} {e : P₃ ⟶ Q₀} {a₃ : Q₀ ⟶ Q₀}
    {u : Q₀ ⟶ Q₁} {v : Q₁ ⟶ Q₂} {w : Q₂ ⟶ Q₃} {x : Q₃ ⟶ Q₄} {y : Q₄ ⟶ Q₅} {z : Q₅ ⟶ Q₆}
    {w₁ : Q₁ ⟶ Q₂'} {v₁ : Q₂' ⟶ Q₃} {w₂ : Q₀ ⟶ Q₁'} {u₁ : Q₁' ⟶ Q₂'} {x₁ : Q₂' ⟶ Q₃'} {v₂ : Q₃' ⟶ Q₄}
    {x₂ : Q₁' ⟶ Q₂''} {u₂ : Q₂'' ⟶ Q₃'} {y₁ : Q₃' ⟶ Q₄'} {v₃ : Q₄' ⟶ Q₅} {y₂ : Q₂'' ⟶ Q₃''} {u₃ : Q₃'' ⟶ Q₄'}
    (γ₁ : a ≫ b ⟶ b ≫ a₁) (γ₂ : a₁ ≫ c ⟶ c ≫ a₂) (γ₃ : a₂ ≫ e ⟶ e ≫ a₃)
    (κ₁ : v ≫ w ⟶ w₁ ≫ v₁) (κ₂ : u ≫ w₁ ⟶ w₂ ≫ u₁) (κ₃ : v₁ ≫ x ⟶ x₁ ≫ v₂) (κ₄ : u₁ ≫ x₁ ⟶ x₂ ≫ u₂)
    (κ₅ : v₂ ≫ y ⟶ y₁ ≫ v₃) (κ₆ : u₂ ≫ y₁ ⟶ y₂ ≫ u₃) :
    a ◁ (b ◁ (c ◁ (e ◁ (u ◁ (α_ v w (x ≫ y ≫ z)).inv)))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (u ◁ (κ₁ ▷ (x ≫ y ≫ z)))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (u ◁ (α_ w₁ v₁ (x ≫ y ≫ z)).hom)))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (α_ u w₁ (v₁ ≫ x ≫ y ≫ z)).inv))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (κ₂ ▷ (v₁ ≫ x ≫ y ≫ z))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (α_ w₂ u₁ (v₁ ≫ x ≫ y ≫ z)).hom))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (u₁ ◁ (α_ v₁ x (y ≫ z)).inv))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (u₁ ◁ (κ₃ ▷ (y ≫ z))))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (u₁ ◁ (α_ x₁ v₂ (y ≫ z)).hom))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (α_ u₁ x₁ (v₂ ≫ y ≫ z)).inv)))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (κ₄ ▷ (v₂ ≫ y ≫ z)))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (α_ x₂ u₂ (v₂ ≫ y ≫ z)).hom)))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (u₂ ◁ (α_ v₂ y z).inv)))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (u₂ ◁ (κ₅ ▷ z))))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (u₂ ◁ (α_ y₁ v₃ z).hom)))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (α_ u₂ y₁ (v₃ ≫ z)).inv))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (κ₆ ▷ (v₃ ≫ z))))))) ≫
      a ◁ (b ◁ (c ◁ (e ◁ (w₂ ◁ (x₂ ◁ (α_ y₂ u₃ (v₃ ≫ z)).hom))))) ≫
      (α_ a b (c ≫ e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).inv ≫
      γ₁ ▷ (c ≫ e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z) ≫
      (α_ b a₁ (c ≫ e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).hom ≫
      b ◁ (α_ a₁ c (e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).inv ≫
      b ◁ (γ₂ ▷ (e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)) ≫
      b ◁ (α_ c a₂ (e ≫ w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).hom ≫
      b ◁ (c ◁ (α_ a₂ e (w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).inv) ≫
      b ◁ (c ◁ (γ₃ ▷ (w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z))) ≫
      b ◁ (c ◁ (α_ e a₃ (w₂ ≫ x₂ ≫ y₂ ≫ u₃ ≫ v₃ ≫ z)).hom) =
    (α_ a b (c ≫ e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z)).inv ≫
      γ₁ ▷ (c ≫ e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z) ≫
      (α_ b a₁ (c ≫ e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z)).hom ≫
      b ◁ (α_ a₁ c (e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z)).inv ≫
      b ◁ (γ₂ ▷ (e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z)) ≫
      b ◁ (α_ c a₂ (e ≫ u ≫ v ≫ w ≫ x ≫ y ≫ z)).hom ≫
      b ◁ (c ◁ (α_ a₂ e (u ≫ v ≫ w ≫ x ≫ y ≫ z)).inv) ≫
      b ◁ (c ◁ (γ₃ ▷ (u ≫ v ≫ w ≫ x ≫ y ≫ z))) ≫
      b ◁ (c ◁ (α_ e a₃ (u ≫ v ≫ w ≫ x ≫ y ≫ z)).hom) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (α_ v w (x ≫ y ≫ z)).inv)))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (κ₁ ▷ (x ≫ y ≫ z)))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (α_ w₁ v₁ (x ≫ y ≫ z)).hom)))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (α_ v₁ x (y ≫ z)).inv))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (κ₃ ▷ (y ≫ z))))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (α_ x₁ v₂ (y ≫ z)).hom))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (x₁ ◁ (α_ v₂ y z).inv)))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (x₁ ◁ (κ₅ ▷ z))))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (u ◁ (w₁ ◁ (x₁ ◁ (α_ y₁ v₃ z).hom)))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (α_ u w₁ (x₁ ≫ y₁ ≫ v₃ ≫ z)).inv))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (κ₂ ▷ (x₁ ≫ y₁ ≫ v₃ ≫ z))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (α_ w₂ u₁ (x₁ ≫ y₁ ≫ v₃ ≫ z)).hom))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (α_ u₁ x₁ (y₁ ≫ v₃ ≫ z)).inv)))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (κ₄ ▷ (y₁ ≫ v₃ ≫ z)))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (α_ x₂ u₂ (y₁ ≫ v₃ ≫ z)).hom)))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (x₂ ◁ (α_ u₂ y₁ (v₃ ≫ z)).inv))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (x₂ ◁ (κ₆ ▷ (v₃ ≫ z))))))) ≫
      b ◁ (c ◁ (e ◁ (a₃ ◁ (w₂ ◁ (x₂ ◁ (α_ y₂ u₃ (v₃ ≫ z)).hom))))) := by
  rw [← cancel_mono (𝟙 _)]
  simp only [Category.assoc]
  rw [← front_cell_comm_w0_r15, ← front_cell_comm_w0_r3, ← front_cell_comm_w1_r15, ← front_cell_comm_w1_r3,
    ← front_cell_comm_w2_r15, ← front_cell_comm_w2_r3]
  rw [← front_cell_comm_w4_r3, ← front_cell_comm_w4_r3, ← front_cell_comm_w5_r3]

end Cattrace
