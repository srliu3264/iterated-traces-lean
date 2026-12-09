import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.Modif
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.BreenRoute
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.XiPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuSForm

/-!
# Region E3 of brick TΞ, part `Core`: the lower route of the full turn closes onto `ν_{A,B⊗C}`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; G2's split `lean/.sandbox/G2/txi_tx/REGIONS.md`; proved by G3 hand RC under the text protocol, 2026-12-02).
Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the two sylleptic axioms (l. 1942-2087), the modification axiom of the
syllepsis and the Breen polytope (l. 1793-1940); the statement is the agent's. Binder `[SyllepticMonoidalBicategoryWeak B]`; generic in three
objects; the symmetry axiom is not used.

`fullTurn_core A B₁ C`: the cells of `xiTurnBot A B₁ C` (the unit of `a` at `(B,C,A)`, the inverse counit of `a` at `(A,B,C)`, `Ξ⁻¹_{A,B,C}`, `Ξ_{C,A,B}`,
the counit of `a` at `(C,A,B)`) followed by `ν_{A⊗B,C}` and the counit of `a` at `(A,B,C)` compose to `ν_{A,B⊗C}` — the statement
`xiTurnTop = xiTurnBot` with the invertible cells `ν_{A⊗B,C}`, `ε^a_{A,B,C}` of `xiTurnTop` moved to the other side.
Proof (four parts, one axiom each). Unfold `Ξ_{X,Y,Z} = R_1(Y,Z,X) ; ε^a_{Z,X,Y} ; R_1(Z,X,Y) ; S_1(Z,Y,X)⁻¹ ; b_{(b_{Y,Z},U_X)} ; X ⊗ ν_{Y,Z}` twice.
(1) `fullTurn_xiPair` (part `XiPair`): the closing `R_1(B,C,A)⁻¹` of `Ξ⁻¹_{A,B,C}` cancels the opening `R_1(B,C,A)` of `Ξ_{C,A,B}`, and the unit/counit
pair of `a_{B,C,A}` is a zigzag. (2) `fullTurn_nuS_split` (part `NuSForm`, Stay's sylleptic axiom against `S`): the frame, `R_1(C,A,B)⁻¹` and
`ν_{A⊗B,C}` become `S_{A,B|C}` and the kills `ν_{A,C} ⊗ B`, `ε^a_{A,C,B}`, `A ⊗ ν_{B,C}`. (3) `fullTurn_breenRoute` (part `BreenRoute`, the sylleptic axiom
against `R` and Breen's axiom): the middle is `b_{(U_A,b_{B,C})}⁻¹` followed by `ν_{A,C⊗B}`. (4) `fullTurn_syllepsis_modif` (part `Modif`, the
modification axiom of `ν`): what is left is `ν_{A,B⊗C}`.

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section FullTurnCore

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **The three-letter core of region E3**: the lower route `xiTurnBot` of the full turn, followed by `ν_{A⊗B,C}` and the counit of the
frame, is the syllepsis `ν_{A,B⊗C}` of the full turn. -/
theorem fullTurn_core (A B₁ C : B) :
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A ≫ braid (B₁ ⊗ C) A) ◁ (assocCounit A B₁ C).inv ⊗≫
      (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ◁ ((threeBlockXiIso A B₁ C).inv ▷ assoc A B₁ C) ⊗≫
      (threeBlockXiIso C A B₁).hom ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
      (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
      (assocCounit A B₁ C).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) =
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      (syllepsis A (B₁ ⊗ C)).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
  have hI := fullTurn_xiPair A B₁ C
    (𝟙 (braid (B₁ ⊗ C) A) ⊗≫
      braid (B₁ ⊗ C) A ◁ (assocCounit A B₁ C).inv ⊗≫
      braid (B₁ ⊗ C) A ◁ ((whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ▷ (assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
      (braidNat (braid B₁ C) (𝟙 A)).inv ▷ ((𝟙 A ⊗ₘ braid C B₁) ≫ assocInv A B₁ C ≫ assoc A B₁ C) ⊗≫
      (braid B₁ C ⊗ₘ 𝟙 A) ◁ ((hexSVar₁ C B₁ A).hom ▷ ((𝟙 A ⊗ₘ braid C B₁) ≫ assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
      ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((hexRVar₁ C A B₁).inv ▷ assoc A B₁ C) ⊗≫
      ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
      𝟙 ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C))
  have hJ := fullTurn_nuS_split A B₁ C
    (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
      braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ ((hexSVar₁ C B₁ A).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁)))
    (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
      (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
      (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
      assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
      (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ (whiskerLeftEquivCounit C (syllepsis A B₁)).hom ⊗≫
      𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C))
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
            braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
            (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A) ◁ (𝟙 (braid (B₁ ⊗ C) A) ⊗≫
            braid (B₁ ⊗ C) A ◁ (assocCounit A B₁ C).inv ⊗≫
            braid (B₁ ⊗ C) A ◁ ((whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ▷ (assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
            (braidNat (braid B₁ C) (𝟙 A)).inv ▷ ((𝟙 A ⊗ₘ braid C B₁) ≫ assocInv A B₁ C ≫ assoc A B₁ C) ⊗≫
            (braid B₁ C ⊗ₘ 𝟙 A) ◁ ((hexSVar₁ C B₁ A).hom ▷ ((𝟙 A ⊗ₘ braid C B₁) ≫ assocInv A B₁ C ≫ assoc A B₁ C)) ⊗≫
            ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((hexRVar₁ C A B₁).inv ▷ assoc A B₁ C) ⊗≫
            ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            𝟙 ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ◁ ((hexRVar₁ B₁ C A).inv ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            (hexRVar₁ A B₁ C).hom ▷ (assoc B₁ C A ≫ braid B₁ (C ⊗ A) ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
            (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((assocCounit B₁ C A).hom ▷ (braid B₁ (C ⊗ A) ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C)) ◁ ((hexRVar₁ B₁ C A).hom ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            𝟙 (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C) ≫ assoc B₁ A C ≫ (𝟙 B₁ ⊗ₘ braid A C) ≫ assocInv B₁ C A ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          simp only [threeBlockXiIso, hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom,
            Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
            (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (assocCounit A B₁ C).inv ⊗≫
            (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
            (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
            braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
            (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ ((hexSVar₁ C B₁ A).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
            𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁ ≫ (𝟙 A ⊗ₘ braid C B₁))) ▷ (assocInv A B₁ C ≫ assoc A B₁ C) ⊗≫
            (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((hexRVar₁ C A B₁).inv ▷ assoc A B₁ C) ⊗≫
            (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ◁ ((assocCounit C A B₁).inv ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
            (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
            (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
            assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ (𝟙 C ⊗ₘ braid B₁ A)) ⊗≫
            (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ (whiskerLeftEquivCounit C (syllepsis A B₁)).hom ⊗≫
            𝟙 (assocInv A B₁ C ≫ braid (A ⊗ B₁) C)) ▷ (assocInv C A B₁ ≫ assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
            (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
            assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
            (assocCounit A B₁ C).hom ⊗≫
            𝟙 (𝟙 (A ⊗ (B₁ ⊗ C)))) ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [hI]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A) ≫ braid (C ⊗ B₁) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ (braid B₁ C ⊗ₘ 𝟙 A)) ◁ (hexSVar₁ C B₁ A).hom ⊗≫
          (hexRVar₁ A B₁ C).hom ▷ ((braid B₁ C ⊗ₘ 𝟙 A) ≫ assoc C B₁ A ≫ (𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          (assocInv A B₁ C ≫ (braid A B₁ ⊗ₘ 𝟙 C)) ◁ ((hexSVar₁ B₁ A C).inv ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          assocInv A B₁ C ◁ ((braidNat (braid A B₁) (𝟙 C)).hom ▷ ((𝟙 C ⊗ₘ braid B₁ A) ≫ assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
          (hexS A B₁ C).hom ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁) ⊗≫
          ((𝟙 A ⊗ₘ braid B₁ C) ≫ assocInv A C B₁) ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (assocCounit A C B₁).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C))) ▷ (𝟙 A ⊗ₘ braid C B₁) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [hJ]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (braidNat (𝟙 A) (braid B₁ C)).inv ▷ (braid (C ⊗ B₁) A ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ ((syllepsis A (C ⊗ B₁)).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [fullTurn_breenRoute A B₁ C]
          bicategory
    _ = _ := fullTurn_syllepsis_modif A B₁ C

end FullTurnCore

end BraidedMonoidalBicategory

end Cattrace
