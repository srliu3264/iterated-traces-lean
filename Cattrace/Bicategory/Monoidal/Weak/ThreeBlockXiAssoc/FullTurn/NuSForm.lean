import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region E3 of brick TΞ, part `NuSForm`: the syllepsis `ν_{A⊗B,C}` through the sylleptic axiom against `S`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; proved by G3 hand RC under the text protocol, 2026-12-02). Source: Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, the sylleptic axiom (3) (l. 1942-2087), in the landed counit form
`syllepsis_hexS_counit_form` (`Weak/SyllepsisCounitForms.lean`, node `lem_syllepsis_hex_counit_form`); the statement is the agent's. Binder
`[SyllepticMonoidalBicategoryWeak B]`; generic in three objects and in two 2-cells `φ`, `θ`.

In `xiTurnBot` followed by `ν_{A⊗B,C}`, `ε^a_{A,B,C}` (step E3a of the stub's docstring) the cells that touch the last braiding `b_{C,A⊗B}` are: the inverse
counit `(ε^a_{A,B,C})⁻¹` of the frame, `R_1(C,A,B)⁻¹` closing it (the cell (x2)⁻¹ of `Ξ⁻¹_{A,B,C}`), the inverse counit `(ε^a_{C,A,B})⁻¹`, and at the end
`ε^a_{C,A,B}`, `ν_{A⊗B,C}`, `ε^a_{A,B,C}`; all other cells act in front of them: `φ` before `R_1(C,A,B)⁻¹` (it produces the letters
`a•_{C,A,B} ⊙ (b_{C,A} ⊗ B) ⊙ a_{A,C,B} ⊙ (A ⊗ b_{C,B})` that `R_1⁻¹` closes) and `θ` after it (it produces `a•_{A,B,C} ⊙ b_{A⊗B,C}`), both arbitrary here.
`fullTurn_nuS_split A B₁ C φ θ`: the whole is `φ`, `θ`, then `S_{A,B|C}` and the kills of the strands `ν_{A,C} ⊗ B`, `ε^a_{A,C,B}`, `A ⊗ ν_{B,C}`.
Proof: the inverse counit of the frame passes `φ`; unfold `R_1(C,A,B)⁻¹` into `R_{C|A,B}⁻¹`, `ε^a_{C,A,B}`, `(η^a_{A,B,C})⁻¹`; the inverse counit meets
`(η^a_{A,B,C})⁻¹` after one interchange (right triangle of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_right`); `ε^a_{C,A,B}` cancels its inverse;
`R_{C|A,B}⁻¹` passes `θ`; `R⁻¹` followed by the bundle `ε^a_{C,A,B}`, `ν_{A⊗B,C}`, `ε^a_{A,B,C}` is `S_{A,B|C}` followed by the strands
(`syllepsis_hexS_counit_form A B₁ C` with one interchange).

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section FullTurnNuSForm

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **Step E3a of region E3** (Stay's sylleptic axiom against `S`): for cells `φ` in front of `R_1(C,A,B)⁻¹` and `θ` behind it, the inverse
counit of the frame, `R_1(C,A,B)⁻¹`, the pair of counits of `a_{C,A,B}`, `ν_{A⊗B,C}` and the counit of the frame compose with `φ`, `θ` to `φ`, `θ`,
`S_{A,B|C}`, `ν_{A,C} ⊗ B`, `ε^a_{A,C,B}`, `A ⊗ ν_{B,C}`. -/
theorem fullTurn_nuS_split (A B₁ C : B)
    (φ : braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A ⟶
      braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁))
    (θ : braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ⟶ assocInv A B₁ C ≫ braid (A ⊗ B₁) C) :
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (assocCounit A B₁ C).inv ⊗≫
      φ ▷ (assocInv A B₁ C ≫ assoc A B₁ C) ⊗≫
      (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((hexRVar₁ C A B₁).inv ▷ assoc A B₁ C) ⊗≫
      (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      θ ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
      (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
      (assocCounit A B₁ C).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) =
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      φ ⊗≫
      θ ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ (assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁))) ⊗≫
      (𝟙 A ⊗ₘ braid B₁ C) ◁ ((assocCounit A C B₁).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
  have hS : hexSSrc A B₁ C ◁ (hexR C A B₁).inv ≫ (syllepsisHexSBundle A B₁ C).hom =
      (hexS A B₁ C).hom ▷ hexRTgt C A B₁ ≫ (syllepsisHexSStrands A B₁ C).hom := by
    have e := whisker_exchange (hexS A B₁ C).hom (hexR C A B₁).inv
    rw [← syllepsis_hexS_counit_form A B₁ C, reassoc_of% e, whiskerLeft_inv_hom_assoc]
  have ex1 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)))
    (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (assocCounit A B₁ C).inv ⊗≫
          𝟙 (assocInv A B₁ C ≫ assoc A B₁ C))
  have ex2 := whisker_exchange (𝟙 (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          assocInv C A B₁ ◁ (hexR C A B₁).inv ⊗≫
          (assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          𝟙 (braid C (A ⊗ B₁) ≫ assoc A B₁ C))
    (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (assocCounit A B₁ C).inv ⊗≫
          𝟙 (assocInv A B₁ C ≫ assoc A B₁ C))
  have ex3 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ⊗≫
          θ ▷ assocInv C A B₁ ⊗≫
          𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C ≫ assocInv C A B₁))
    (𝟙 ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (hexR C A B₁).inv ⊗≫
          𝟙 (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C))
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          ((braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (assocCounit A B₁ C).inv ⊗≫
          𝟙 (assocInv A B₁ C ≫ assoc A B₁ C)) ≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁))) ▷ (assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((hexRVar₁ C A B₁).inv ▷ assoc A B₁ C) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          θ ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ◁ (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (assocCounit A B₁ C).inv ⊗≫
          𝟙 (assocInv A B₁ C ≫ assoc A B₁ C)) ≫
          (𝟙 (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          assocInv C A B₁ ◁ (hexR C A B₁).inv ⊗≫
          (assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          𝟙 (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ▷ (assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ braid C (A ⊗ B₁)) ◁ ((assocUnit A B₁ C).inv ▷ assoc A B₁ C) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          θ ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [ex1]
          simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ◁ (hexR C A B₁).inv ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ braid C (A ⊗ B₁)) ◁ (assoc A B₁ C ◁ (assocCounit A B₁ C).inv ≫ (α_ (assoc A B₁ C) (assocInv A B₁ C) (assoc A B₁ C)).inv ≫ (assocUnit A B₁ C).inv ▷ assoc A B₁ C) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          θ ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [ex2]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ◁ (hexR C A B₁).inv ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ (((assocCounit C A B₁).hom ≫ (assocCounit C A B₁).inv) ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          θ ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [assocCounit_inv_assocUnit_inv_right A B₁ C]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          ((braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ◁ (𝟙 ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (hexR C A B₁).inv ⊗≫
          𝟙 (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁) ⊗≫
          θ ▷ assocInv C A B₁ ⊗≫
          𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C ≫ assocInv C A B₁)) ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [Iso.hom_inv_id (assocCounit C A B₁)]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          φ ⊗≫
          θ ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (hexSSrc A B₁ C ◁ (hexR C A B₁).inv ≫ (syllepsisHexSBundle A B₁ C).hom) ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [ex3]
          simp only [syllepsisHexSBundle, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = _ := by
          rw [hS]
          simp only [syllepsisHexSStrands, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory

end FullTurnNuSForm

end BraidedMonoidalBicategory

end Cattrace
