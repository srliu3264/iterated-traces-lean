import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region E3 of brick TΞ, part `XiPair`: the closing `R_1` of `Ξ⁻¹_{A,B,C}` meets the opening `R_1` of `Ξ_{C,A,B}`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; proved by G3 hand RC under the text protocol, 2026-12-02). Generic in three objects of a monoidal bicategory
with the braiding and its hexagon modifications (`[BraidedMonoidalBicategoryHexStructWeak B]`) and in a 2-cell `ψ`; no axiom of the braiding is
used, only the right triangle identity of the associator's adjoint equivalence and the interchange law.

In `xiTurnBot` the unit `η^a_{B,C,A}` splits the full turn `b_{A,B⊗C} ⊙ b_{B⊗C,A}`; the cells of `Ξ⁻¹_{A,B,C}` up to its last one act behind the inserted
`a•_{B,C,A}` (they are the cell `ψ` here, arbitrary); then `R_1(B,C,A)⁻¹` closes `b_{B,C⊗A}` (the last cell (x1)⁻¹ of `Ξ⁻¹_{A,B,C}`), `R_1(A,B,C)` opens
`b_{A,B⊗C}` (the cell (x1) of `Ξ_{C,A,B}`), the counit `ε^a_{B,C,A}` cancels its last letter against the inserted `a_{B,C,A}`, and `R_1(B,C,A)` opens
`b_{B,C⊗A}` again (the cell (x2) of `Ξ_{C,A,B}`). `fullTurn_xiPair A B₁ C ψ`: this is `ψ` followed by `R_1(A,B,C)` alone.
Proof: `R_1(B,C,A)⁻¹` passes `R_1(A,B,C)`, `ε^a_{B,C,A}` by the interchange law and cancels `R_1(B,C,A)`; `η^a_{B,C,A}` passes `ψ` and `R_1(A,B,C)`
(two interchanges) and meets `ε^a_{B,C,A}`: right triangle of `a` at `(B,C,A)` (`assocUnit_assocCounit_right`).

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section FullTurnXiPair

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **Step 1 of region E3** (the unit/counit pair of `a_{B,C,A}` and the pair `R_1(B,C,A)⁻¹`, `R_1(B,C,A)` in `Ξ⁻¹_{A,B,C} ; Ξ_{C,A,B}`): for every cell
`ψ` behind the inserted `a•_{B,C,A}`, the unit, `ψ`, `R_1(B,C,A)⁻¹`, `R_1(A,B,C)`, the counit and `R_1(B,C,A)` compose to `ψ` followed by `R_1(A,B,C)`. -/
theorem fullTurn_xiPair (A B₁ C : B)
    (ψ : braid (B₁ ⊗ C) A ⟶
      (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) :
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A) ◁ ψ ⊗≫
      (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ◁ ((hexRVar₁ B₁ C A).inv ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      (hexRVar₁ A B₁ C).hom ▷ (assoc B₁ C A ≫ braid B₁ (C ⊗ A) ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
      (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocCounit B₁ C A).hom ▷ (braid B₁ (C ⊗ A) ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((hexRVar₁ B₁ C A).hom ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) =
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      braid A (B₁ ⊗ C) ◁ ψ ⊗≫
      (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
      𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
  have ex1 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ assoc B₁ C A ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ (assocCounit B₁ C A).hom ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)))
    (𝟙 (assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ⊗≫
          (hexRVar₁ B₁ C A).inv ⊗≫
          𝟙 (braid B₁ (C ⊗ A)))
  have ex2 := whisker_exchange (𝟙 (𝟙 ((B₁ ⊗ C) ⊗ A)) ⊗≫
          (assocUnit B₁ C A).hom ⊗≫
          𝟙 (assoc B₁ C A ≫ assocInv B₁ C A))
    (𝟙 (braid (B₁ ⊗ C) A) ⊗≫
          ψ ⊗≫
          𝟙 ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C))
  have ex3 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C)) ⊗≫
          (hexRVar₁ A B₁ C).hom ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A))
    (𝟙 (𝟙 ((B₁ ⊗ C) ⊗ A)) ⊗≫
          (assocUnit B₁ C A).hom ⊗≫
          𝟙 (assoc B₁ C A ≫ assocInv B₁ C A))
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A) ◁ ψ ⊗≫
          ((braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ◁ (𝟙 (assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ⊗≫
          (hexRVar₁ B₁ C A).inv ⊗≫
          𝟙 (braid B₁ (C ⊗ A))) ≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ assoc B₁ C A ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ (assocCounit B₁ C A).hom ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C))) ▷ braid B₁ (C ⊗ A)) ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((hexRVar₁ B₁ C A).hom ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A) ◁ ψ ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ (assoc B₁ C A ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocCounit B₁ C A).hom ▷ (assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ (((hexRVar₁ B₁ C A).inv ≫ (hexRVar₁ B₁ C A).hom) ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
          rw [ex1]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ((𝟙 (𝟙 ((B₁ ⊗ C) ⊗ A)) ⊗≫
          (assocUnit B₁ C A).hom ⊗≫
          𝟙 (assoc B₁ C A ≫ assocInv B₁ C A)) ▷ braid (B₁ ⊗ C) A ≫
          (assoc B₁ C A ≫ assocInv B₁ C A) ◁ (𝟙 (braid (B₁ ⊗ C) A) ⊗≫
          ψ ⊗≫
          𝟙 ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C))) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ (assoc B₁ C A ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocCounit B₁ C A).hom ▷ (assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
          rw [Iso.inv_hom_id (hexRVar₁ B₁ C A)]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ψ ⊗≫
          (braid A (B₁ ⊗ C) ◁ (𝟙 (𝟙 ((B₁ ⊗ C) ⊗ A)) ⊗≫
          (assocUnit B₁ C A).hom ⊗≫
          𝟙 (assoc B₁ C A ≫ assocInv B₁ C A)) ≫
          (𝟙 (braid A (B₁ ⊗ C)) ⊗≫
          (hexRVar₁ A B₁ C).hom ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A)) ▷ (assoc B₁ C A ≫ assocInv B₁ C A)) ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocCounit B₁ C A).hom ▷ (assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
          rw [← ex2]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ψ ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocInv B₁ C A ◁ (assocUnit B₁ C A).hom ≫ (α_ (assocInv B₁ C A) (assoc B₁ C A) (assocInv B₁ C A)).inv ≫ (assocCounit B₁ C A).hom ▷ assocInv B₁ C A) ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) := by
          rw [ex3]
          bicategory
    _ = _ := by
          rw [assocUnit_assocCounit_right B₁ C A]
          bicategory

end FullTurnXiPair

end BraidedMonoidalBicategory

end Cattrace
