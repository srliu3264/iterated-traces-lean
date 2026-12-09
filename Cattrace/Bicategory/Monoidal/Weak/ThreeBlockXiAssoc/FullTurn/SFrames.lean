import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region E3 of brick TΞ, part `SFrames`: two `S`-variations that share an associator

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; proved by G3 hand RC under the text protocol, 2026-12-02). Generic in three objects of a monoidal bicategory
with the braiding and its hexagon modifications (`[BraidedMonoidalBicategoryHexStructWeak B]`); no axiom of the braiding is used, only the right
triangle identity of the associator's adjoint equivalence and the interchange law.

`fullTurn_hexSVar₁_pair A B₁ C`: on the word `a_{B,A,C} ⊙ (B ⊗ b_{A,C}) ⊙ a•_{B,C,A} ⊙ (b_{B,C} ⊗ A) ⊙ b_{C⊗B,A}`, opening the block braiding `b_{C⊗B,A}` by
`S_1(C,B,A)` (`hexSVar₁`) and closing the first five letters by `S_1(B,A,C)⁻¹` — the factor (x3) of `Ξ⁻¹_{A,B,C}` followed by the factor (x3) of `Ξ_{C,A,B}`,
which share the letter `a_{C,B,A}` — equals closing the first four letters by `S'_1(B,A,C)⁻¹` (`hexSVarFirst`) and opening `a•_{C,B,A} ⊙ b_{C⊗B,A}` by
`S''_1(C,B,A)` (`hexSVarLast`), the two cells of Breen's right route. Proof: unfold the variations into `S_{C,B|A}`, `S_{B,A|C}`, the units and
counits of `a`; two interchanges bring the unit `η^a_{C,B,A}` of the first next to the counit `ε^a_{C,B,A}` of the second; right triangle of `a` at
`(C,B,A)` (`assocUnit_assocCounit_right`).

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section FullTurnSFrames

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `S_1(C,B,A)` followed by `S_1(B,A,C)⁻¹` (they share `a_{C,B,A}`) is `S'_1(B,A,C)⁻¹` followed by `S''_1(C,B,A)` (one right triangle of `a`,
two interchanges). -/
theorem fullTurn_hexSVar₁_pair (A B₁ C : B) :
    𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
      (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (hexSVar₁ C B₁ A).hom ⊗≫
      (hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
      𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) =
    𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
      (hexSVarFirst B₁ A C).inv ▷ braid (C ⊗ B₁) A ⊗≫
      braid (B₁ ⊗ A) C ◁ (hexSVarLast C B₁ A).hom ⊗≫
      𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) := by
  have ex1 := whisker_exchange (𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ⊗≫
          assoc B₁ A C ◁ (hexS B₁ A C).inv ⊗≫
          (assocUnit B₁ A C).inv ▷ (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A))
    (𝟙 (braid (C ⊗ B₁) A) ⊗≫
          braid (C ⊗ B₁) A ◁ (assocCounit A C B₁).inv ⊗≫
          (assocUnit C B₁ A).hom ▷ (braid (C ⊗ B₁) A ≫ assocInv A C B₁ ≫ assoc A C B₁) ⊗≫
          assoc C B₁ A ◁ ((hexS C B₁ A).hom ▷ assoc A C B₁) ⊗≫
          𝟙 (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁))
  have ex2 := whisker_exchange (𝟙 (assocInv C B₁ A ≫ assoc C B₁ A) ⊗≫
          (assocCounit C B₁ A).hom ⊗≫
          𝟙 (𝟙 (C ⊗ (B₁ ⊗ A))))
    (𝟙 (assocInv C B₁ A ≫ braid (C ⊗ B₁) A ≫ assocInv A C B₁) ⊗≫
          (hexS C B₁ A).hom ⊗≫
          𝟙 ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁)))
  calc _ = 𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          ((assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (𝟙 (braid (C ⊗ B₁) A) ⊗≫
          braid (C ⊗ B₁) A ◁ (assocCounit A C B₁).inv ⊗≫
          (assocUnit C B₁ A).hom ▷ (braid (C ⊗ B₁) A ≫ assocInv A C B₁ ≫ assoc A C B₁) ⊗≫
          assoc C B₁ A ◁ ((hexS C B₁ A).hom ▷ assoc A C B₁) ⊗≫
          𝟙 (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ≫
          (𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ⊗≫
          assoc B₁ A C ◁ (hexS B₁ A C).inv ⊗≫
          (assocUnit B₁ A C).inv ▷ (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A)) ▷ (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          braid (B₁ ⊗ A) C ◁ ((assocCounit C B₁ A).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) := by
          simp only [hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
            Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory
    _ = 𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          assoc B₁ A C ◁ ((hexS B₁ A C).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          (assocUnit B₁ A C).inv ▷ (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ◁ (assocCounit A C B₁).inv ⊗≫
          (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A) ◁ ((assocUnit C B₁ A).hom ▷ (braid (C ⊗ B₁) A ≫ assocInv A C B₁ ≫ assoc A C B₁)) ⊗≫
          braid (B₁ ⊗ A) C ◁ (((assocInv C B₁ A ≫ assoc C B₁ A) ◁ (𝟙 (assocInv C B₁ A ≫ braid (C ⊗ B₁) A ≫ assocInv A C B₁) ⊗≫
          (hexS C B₁ A).hom ⊗≫
          𝟙 ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁))) ≫
          (𝟙 (assocInv C B₁ A ≫ assoc C B₁ A) ⊗≫
          (assocCounit C B₁ A).hom ⊗≫
          𝟙 (𝟙 (C ⊗ (B₁ ⊗ A)))) ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁))) ▷ assoc A C B₁) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) := by
          rw [ex1]
          bicategory
    _ = 𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          assoc B₁ A C ◁ ((hexS B₁ A C).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          (assocUnit B₁ A C).inv ▷ (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (braid (B₁ ⊗ A) C ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ◁ (assocCounit A C B₁).inv ⊗≫
          braid (B₁ ⊗ A) C ◁ ((assocInv C B₁ A ◁ (assocUnit C B₁ A).hom ≫ (α_ (assocInv C B₁ A) (assoc C B₁ A) (assocInv C B₁ A)).inv ≫ (assocCounit C B₁ A).hom ▷ assocInv C B₁ A) ▷ (braid (C ⊗ B₁) A ≫ assocInv A C B₁ ≫ assoc A C B₁)) ⊗≫
          braid (B₁ ⊗ A) C ◁ ((hexS C B₁ A).hom ▷ assoc A C B₁) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) := by
          rw [ex2]
          bicategory
    _ = _ := by
          rw [assocUnit_assocCounit_right C B₁ A]
          simp only [hexSVarFirst, hexSVarLast, varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
            Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
            whiskerRightIso_inv]
          bicategory

end FullTurnSFrames

end BraidedMonoidalBicategory

end Cattrace
