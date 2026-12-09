import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.SFrames
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuRVar
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR1

/-!
# Region E3 of brick TΞ, part `BreenRoute`: the middle of the full turn is the second-slot slide followed by `ν_{A,C⊗B}`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; proved by G3 hand RC under the text protocol, 2026-12-02). Source: Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, the Breen polytope (l. 1793-1940) and the sylleptic axiom (2) (l. 1942-2087); the
statement is the agent's. Binder `[SyllepticMonoidalBicategoryWeak B]`; generic in three objects.

`fullTurn_breenRoute A B₁ C` (steps E3b and E3d of the stub's docstring): on the word `b_{A,B⊗C} ⊙ (b_{B,C} ⊗ A) ⊙ b_{C⊗B,A}` the cells of `xiTurnBot` between the
slide `b_{(b_{B,C},U_A)}⁻¹` and the last kill `A ⊗ ν_{B,C}` — `S_1(C,B,A)` (from `Ξ⁻¹_{A,B,C}`), `R_1(A,B,C)`, `S_1(B,A,C)⁻¹`, `b_{(b_{A,B},U_C)}`, `C ⊗ ν_{A,B}` (from
`Ξ_{C,A,B}`), then `S_{A,B|C}`, `ν_{A,C} ⊗ B`, `ε^a_{A,C,B}` (from `ν_{A⊗B,C}`, part `NuSForm`) — compose to the second-slot slide `b_{(U_A,b_{B,C})}⁻¹` followed
by `ν_{A,C⊗B}`.
Proof: `R_1(A,B,C)` passes `S_1(C,B,A)`; the two `S_1` are `S'_1(B,A,C)⁻¹`, `S''_1(C,B,A)` (`fullTurn_hexSVar₁_pair`); `S''_1(C,B,A)` passes the slide
`b_{(b_{A,B},U_C)}`; `S_{A,B|C}` is `S''_1(A,B,C)` followed by `(η^a_{C,A,B})⁻¹` (the landed `hexSVarLast_assocUnit_inv_eq_hexS`) and `S''_1(A,B,C)` passes
`S''_1(C,B,A)`, `C ⊗ ν_{A,B}`; the last five cells are `R_1(A,C,B)⁻¹` followed by `ν_{A,C⊗B}` (`syllepsis_hexR_counit_form_var₁`, the sylleptic axiom against
`R`); what is left in front of `ν_{A,C⊗B}` — `R_1(A,B,C)`, `S'_1(B,A,C)⁻¹`, `b_{(b_{A,B},U_C)}`, `S''_1(A,B,C)`, `R_1(A,C,B)⁻¹` — is the inverse of
`braidNatSndViaBreen A B C`, i.e. `b_{(U_A,b_{B,C})}⁻¹` by the landed `braidNat_snd_eq_viaBreen A B C` (Breen's axiom).

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section FullTurnBreenRoute

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **Steps E3b, E3d of region E3** (the sylleptic axiom against `R` and Breen's axiom): `S_1(C,B,A)`, `R_1(A,B,C)`, `S_1(B,A,C)⁻¹`,
`b_{(b_{A,B},U_C)}`, `C ⊗ ν_{A,B}`, `S_{A,B|C}`, `ν_{A,C} ⊗ B`, `ε^a_{A,C,B}` compose to `b_{(U_A,b_{B,C})}⁻¹` followed by `ν_{A,C⊗B}`. -/
theorem fullTurn_breenRoute (A B₁ C : B) :
    𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (hexSVar₁ C B₁ A).hom ⊗≫
      (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
      (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
      assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
      (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
      (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
      ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
      (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) =
    𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
      (braidNat (𝟙 A) (braid B₁ C)).inv ▷ braid (C ⊗ B₁) A ⊗≫
      (𝟙 A ⊗ₘ braid B₁ C) ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
  have ex1 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ (braid B₁ C ⊗ₘ 𝟙 A) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)))
    (𝟙 (braid (C ⊗ B₁) A) ⊗≫
          (hexSVar₁ C B₁ A).hom ⊗≫
          𝟙 (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁))
  have ex2 := whisker_exchange (𝟙 ((braid A B₁ ⊗ₘ 𝟙 C) ≫ braid (B₁ ⊗ A) C) ⊗≫
          (braidNat (braid A B₁) (𝟙 C)).hom ⊗≫
          𝟙 (braid (A ⊗ B₁) C ≫ (𝟙 C ⊗ₘ braid A B₁)))
    (𝟙 (assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexSVarLast C B₁ A).hom ⊗≫
          𝟙 ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁))
  have ex3 := whisker_exchange (𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ⊗≫
          (hexSVarLast A B₁ C).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁))
    (𝟙 ((𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (𝟙 C ⊗ₘ braid A B₁) ◁ (hexSVarLast C B₁ A).hom ⊗≫
          (whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          𝟙 (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁))
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          ((braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (𝟙 (braid (C ⊗ B₁) A) ⊗≫
          (hexSVar₁ C B₁ A).hom ⊗≫
          𝟙 (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ (braid B₁ C ⊗ₘ 𝟙 A) ⊗≫
          𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A))) ▷ (assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ (𝟙 (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (hexSVar₁ C B₁ A).hom ⊗≫
          (hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          𝟙 (braid (B₁ ⊗ A) C ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          rw [ex1]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVarFirst B₁ A C).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          assocInv A B₁ C ◁ (((braid A B₁ ⊗ₘ 𝟙 C) ≫ braid (B₁ ⊗ A) C) ◁ (𝟙 (assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexSVarLast C B₁ A).hom ⊗≫
          𝟙 ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ≫
          (𝟙 ((braid A B₁ ⊗ₘ 𝟙 C) ≫ braid (B₁ ⊗ A) C) ⊗≫
          (braidNat (braid A B₁) (𝟙 C)).hom ⊗≫
          𝟙 (braid (A ⊗ B₁) C ≫ (𝟙 C ⊗ₘ braid A B₁))) ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          rw [fullTurn_hexSVar₁_pair A B₁ C]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVarFirst B₁ A C).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A)) ⊗≫
          ((assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ (𝟙 ((𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (𝟙 C ⊗ₘ braid A B₁) ◁ (hexSVarLast C B₁ A).hom ⊗≫
          (whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          𝟙 (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ≫
          (𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ⊗≫
          (hexSVarLast A B₁ C).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁)) ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁)) ◁ ((assocUnit C A B₁).inv ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          rw [ex2]
          rw [← hexSVarLast_assocUnit_inv_eq_hexS A B₁ C]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVarFirst B₁ A C).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A)) ⊗≫
          (hexSVarLast A B₁ C).hom ▷ ((𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁)) ◁ (hexSVarLast C B₁ A).hom ⊗≫
          (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁)) ◁ ((assocUnit C A B₁).inv ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          assocInv A C B₁ ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁)))) ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          rw [ex3]
          bicategory
    _ = _ := by
          rw [syllepsis_hexR_counit_form_var₁ A B₁ C]
          rw [braidNat_snd_eq_viaBreen A B₁ C]
          simp only [braidNatSndViaBreen, breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
            whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory

end FullTurnBreenRoute

end BraidedMonoidalBicategory

end Cattrace
