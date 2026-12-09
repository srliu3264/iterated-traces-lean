import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Region E3 of brick TΞ, part `Modif`: the syllepsis of a full turn through the modification axiom

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; G2's split `lean/.sandbox/G2/txi_tx/REGIONS.md`; proved by G3 hand RC under the text protocol, 2026-12-02).
Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the modification axiom of the syllepsis (l. 1942-1954); the statement is
the agent's. Generic in three objects of a braided monoidal bicategory with a syllepsis (`[SyllepticMonoidalBicategoryStructWeak B]`); no axiom
of the class is used besides the modification axiom of `ν`.

`fullTurn_syllepsis_modif A B₁ C` (step E3c of the stub's docstring): on the full turn `b_{A,B⊗C} ⊙ b_{B⊗C,A}`, inserting `A ⊗ b_{B,C}`,
`A ⊗ b_{C,B}` by `(A ⊗ ν_{B,C})⁻¹`, sliding `b_{B,C}` back through both braidings (`b_{(b_{B,C},U_A)}⁻¹`, `b_{(U_A,b_{B,C})}⁻¹`), closing the full turn
`b_{A,C⊗B} ⊙ b_{C⊗B,A}` by `ν_{A,C⊗B}` and killing the two inserted letters by `A ⊗ ν_{B,C}` is `ν_{A,B⊗C}`.
Proof: the field `syllepsis_naturality (𝟙 A) (braid B₁ C)` writes `(A ⊗ b_{B,C}) ◁ ν_{A,C⊗B}` as the two naturality cells followed by
`ν_{A,B⊗C} ▷ (A ⊗ b_{B,C})`; the naturality cells cancel their inverses; `ν_{A,B⊗C}` passes the insertion by the interchange law; `(A ⊗ ν)⁻¹ ; A ⊗ ν = 1`.

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section FullTurnModif

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Step E3c of region E3** (the modification axiom of `ν` at `(U_A, b_{B,C})`): `(A ⊗ ν_{B,C})⁻¹`, the two slides of `b_{B,C}` through the full
turn, `ν_{A,C⊗B}` and `A ⊗ ν_{B,C}` compose to `ν_{A,B⊗C}`. -/
theorem fullTurn_syllepsis_modif (A B₁ C : B) :
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
      braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (braidNat (𝟙 A) (braid B₁ C)).inv ▷ (braid (C ⊗ B₁) A ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (𝟙 A ⊗ₘ braid B₁ C) ◁ ((syllepsis A (C ⊗ B₁)).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
      (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) =
    𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
      (syllepsis A (B₁ ⊗ C)).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
  have hmod : (𝟙 A ⊗ₘ braid B₁ C) ◁ (syllepsis A (C ⊗ B₁)).hom ≫ (ρ_ (𝟙 A ⊗ₘ braid B₁ C)).hom ≫ (λ_ (𝟙 A ⊗ₘ braid B₁ C)).inv =
      (syllepsisSrcNat (𝟙 A) (braid B₁ C)).hom ≫ (syllepsis A (B₁ ⊗ C)).hom ▷ (𝟙 A ⊗ₘ braid B₁ C) :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (𝟙 A) (braid B₁ C)
  have hM : 𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ braid A (C ⊗ B₁) ≫ braid (C ⊗ B₁) A) ⊗≫
      (𝟙 A ⊗ₘ braid B₁ C) ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) =
      𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ braid A (C ⊗ B₁) ≫ braid (C ⊗ B₁) A) ⊗≫
      (braidNat (𝟙 A) (braid B₁ C)).hom ▷ braid (C ⊗ B₁) A ⊗≫
      braid A (B₁ ⊗ C) ◁ (braidNat (braid B₁ C) (𝟙 A)).hom ⊗≫
      (syllepsis A (B₁ ⊗ C)).hom ▷ (𝟙 A ⊗ₘ braid B₁ C) ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
    calc _ = 𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ braid A (C ⊗ B₁) ≫ braid (C ⊗ B₁) A) ⊗≫
            ((𝟙 A ⊗ₘ braid B₁ C) ◁ (syllepsis A (C ⊗ B₁)).hom ≫ (ρ_ (𝟙 A ⊗ₘ braid B₁ C)).hom ≫ (λ_ (𝟙 A ⊗ₘ braid B₁ C)).inv) ⊗≫
            𝟙 ((𝟙 A ⊗ₘ braid B₁ C)) := by
          bicategory
      _ = _ := by
          rw [hmod]
          simp only [syllepsisSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          bicategory
  have ex1 := whisker_exchange (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))))
    (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ (𝟙 A ⊗ₘ braid C B₁)))
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (braidNat (𝟙 A) (braid B₁ C)).inv ▷ (braid (C ⊗ B₁) A ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ braid A (C ⊗ B₁) ≫ braid (C ⊗ B₁) A) ⊗≫
          (𝟙 A ⊗ₘ braid B₁ C) ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C))) ▷ (𝟙 A ⊗ₘ braid C B₁) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).inv ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          ((braidNat (𝟙 A) (braid B₁ C)).inv ≫ (braidNat (𝟙 A) (braid B₁ C)).hom) ▷ (braid (C ⊗ B₁) A ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          braid A (B₁ ⊗ C) ◁ ((braidNat (braid B₁ C) (𝟙 A)).hom ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ▷ ((𝟙 A ⊗ₘ braid B₁ C) ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [hM]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          braid A (B₁ ⊗ C) ◁ (((braidNat (braid B₁ C) (𝟙 A)).inv ≫ (braidNat (braid B₁ C) (𝟙 A)).hom) ▷ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ▷ ((𝟙 A ⊗ₘ braid B₁ C) ≫ (𝟙 A ⊗ₘ braid C B₁)) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [Iso.inv_hom_id (braidNat (𝟙 A) (braid B₁ C))]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          ((braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ◁ (𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid B₁ C) ≫ (𝟙 A ⊗ₘ braid C B₁))) ≫
          (𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C)))) ▷ ((𝟙 A ⊗ₘ braid B₁ C) ≫ (𝟙 A ⊗ₘ braid C B₁))) ⊗≫
          (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [Iso.inv_hom_id (braidNat (braid B₁ C) (𝟙 A))]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          ((whiskerLeftEquivCounit A (syllepsis B₁ C)).inv ≫ (whiskerLeftEquivCounit A (syllepsis B₁ C)).hom) ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [ex1]
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id (whiskerLeftEquivCounit A (syllepsis B₁ C))]
          bicategory

end FullTurnModif

end BraidedMonoidalBicategory

end Cattrace
