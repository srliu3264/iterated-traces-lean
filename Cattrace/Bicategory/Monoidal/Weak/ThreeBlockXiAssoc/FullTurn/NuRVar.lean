import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region E3 of brick TΞ, part `NuRVar`: the sylleptic axiom against `R`, on the hexagon variations

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn` (DAG node `lem_three_block_xi_full_turn`, region E3 of
`lem_three_block_xi_associativity`; proved by G3 hand RC under the text protocol, 2026-12-02). Source: Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, the sylleptic axiom (2) (l. 1942-2087), in the landed counit form
`syllepsis_hexR_counit_form` (`Weak/SyllepsisCounitForms.lean`, node `lem_syllepsis_hex_counit_form`); the statement is the agent's. Binder
`[SyllepticMonoidalBicategoryWeak B]`.

`syllepsis_hexR_counit_form_var₁ A B₁ C` (the R-twin of `syllepsis_hexS_counit_form_varFirst`, at the letters `(X, Y, Z) = (A, C, B₁)` of
`syllepsis_hexR_counit_form`): on the word `a•_{A,C,B} ⊙ (b_{A,C} ⊗ B) ⊙ a_{C,A,B} ⊙ (C ⊗ b_{A,B}) ⊙ a•_{C,B,A} ⊙ b_{C⊗B,A}` — the target of `R_1(A,C,B)` followed
by `b_{C⊗B,A}` — opening `a•_{C,B,A} ⊙ b_{C⊗B,A}` by `S''_1(C,B,A)` (`hexSVarLast`), killing the strands by `C ⊗ ν_{A,B}`, `(η^a_{C,A,B})⁻¹`, `ν_{A,C} ⊗ B` and the
frame by `ε^a_{A,C,B}` equals closing the first five letters by `R_1(A,C,B)⁻¹` and killing the full turn by `ν_{A,C⊗B}`.
Proof: unfold `S''_1(C,B,A)` into the inverse counit of `a` at `(A,C,B)` and `S_{C,B|A}`; `S_{C,B|A}` and the three kills are
`R_{A|C,B}⁻¹` followed by the bundle `(η^a_{C,B,A})⁻¹`, `ν_{A,C⊗B}`, `(η^a_{A,C,B})⁻¹` (`syllepsis_hexR_counit_form A C B₁`); the inserted counit meets
`(η^a_{A,C,B})⁻¹` after one interchange (right triangle of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_right`); one more interchange gives the
order of `R_1(A,C,B)⁻¹`.

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `b = braid`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `⊗≫` inserts the
associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section FullTurnNuRVar

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **Step E3b of region E3** (Stay's sylleptic axiom against `R`, on the variations): `S''_1(C,B,A)`, the kills `C ⊗ ν_{A,B}`,
`(η^a_{C,A,B})⁻¹`, `ν_{A,C} ⊗ B` and `ε^a_{A,C,B}` compose to `R_1(A,C,B)⁻¹` followed by `ν_{A,C⊗B}`. -/
theorem syllepsis_hexR_counit_form_var₁ (A B₁ C : B) :
    𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
      (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁)) ◁ (hexSVarLast C B₁ A).hom ⊗≫
      (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁) ◁ ((whiskerLeftEquivCounit C (syllepsis A B₁)).hom ▷ (assocInv C A B₁ ≫ (braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
      (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁)) ◁ ((assocUnit C A B₁).inv ▷ ((braid C A ⊗ₘ 𝟙 B₁) ≫ assoc A C B₁)) ⊗≫
      assocInv A C B₁ ◁ ((whiskerRightEquivCounit (syllepsis A C) B₁).hom ▷ assoc A C B₁) ⊗≫
      (assocCounit A C B₁).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) =
    𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
      (hexRVar₁ A C B₁).inv ▷ braid (C ⊗ B₁) A ⊗≫
      (syllepsis A (C ⊗ B₁)).hom ⊗≫
      𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) := by
  have hR : hexRTgt A C B₁ ◁ (hexS C B₁ A).hom ≫ (syllepsisHexRStrands A C B₁).hom =
      (hexR A C B₁).inv ▷ hexSSrc C B₁ A ≫ (syllepsisHexRBundle A C B₁).hom := by
    rw [← syllepsis_hexR_counit_form A C B₁, inv_hom_whiskerRight_assoc]
  have ex1 := whisker_exchange (𝟙 ((braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexR A C B₁).inv ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (assoc A C B₁ ≫ braid A (C ⊗ B₁)) ◁ ((assocUnit C B₁ A).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          assoc A C B₁ ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
          𝟙 (assoc A C B₁))
    (𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) ⊗≫
          (assocCounit A C B₁).inv ⊗≫
          𝟙 (assocInv A C B₁ ≫ assoc A C B₁))
  have ex2 := whisker_exchange (𝟙 (assocInv A C B₁ ≫ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))))
    (𝟙 (braid A (C ⊗ B₁) ≫ assoc C B₁ A ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          braid A (C ⊗ B₁) ◁ ((assocUnit C B₁ A).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          (syllepsis A (C ⊗ B₁)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))))
  calc _ = 𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ◁ (assocCounit A C B₁).inv ⊗≫
          assocInv A C B₁ ◁ ((hexRTgt A C B₁ ◁ (hexS C B₁ A).hom ≫ (syllepsisHexRStrands A C B₁).hom) ▷ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) := by
          simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
            whiskerLeftIso_hom, whiskerRightIso_hom]
          simp only [syllepsisHexRStrands, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          assocInv A C B₁ ◁ (((braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ◁ (𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) ⊗≫
          (assocCounit A C B₁).inv ⊗≫
          𝟙 (assocInv A C B₁ ≫ assoc A C B₁)) ≫
          (𝟙 ((braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (hexR A C B₁).inv ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          (assoc A C B₁ ≫ braid A (C ⊗ B₁)) ◁ ((assocUnit C B₁ A).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          assoc A C B₁ ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
          𝟙 (assoc A C B₁)) ▷ (assocInv A C B₁ ≫ assoc A C B₁)) ⊗≫
          assocInv A C B₁ ◁ ((assocUnit A C B₁).inv ▷ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) := by
          rw [hR]
          simp only [syllepsisHexRBundle, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          assocInv A C B₁ ◁ ((hexR A C B₁).inv ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A)) ⊗≫
          (assocInv A C B₁ ≫ assoc A C B₁ ≫ braid A (C ⊗ B₁)) ◁ ((assocUnit C B₁ A).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          (assocInv A C B₁ ≫ assoc A C B₁) ◁ (syllepsis A (C ⊗ B₁)).hom ⊗≫
          assocInv A C B₁ ◁ (assoc A C B₁ ◁ (assocCounit A C B₁).inv ≫ (α_ (assoc A C B₁) (assocInv A C B₁) (assoc A C B₁)).inv ≫ (assocUnit A C B₁).inv ▷ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) := by
          rw [ex1]
          bicategory
    _ = 𝟙 (assocInv A C B₁ ≫ (braid A C ⊗ₘ 𝟙 B₁) ≫ assoc C A B₁ ≫ (𝟙 C ⊗ₘ braid A B₁) ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          assocInv A C B₁ ◁ ((hexR A C B₁).inv ▷ (assocInv C B₁ A ≫ braid (C ⊗ B₁) A)) ⊗≫
          ((assocInv A C B₁ ≫ assoc A C B₁) ◁ (𝟙 (braid A (C ⊗ B₁) ≫ assoc C B₁ A ≫ assocInv C B₁ A ≫ braid (C ⊗ B₁) A) ⊗≫
          braid A (C ⊗ B₁) ◁ ((assocUnit C B₁ A).inv ▷ braid (C ⊗ B₁) A) ⊗≫
          (syllepsis A (C ⊗ B₁)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁)))) ≫
          (𝟙 (assocInv A C B₁ ≫ assoc A C B₁) ⊗≫
          (assocCounit A C B₁).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁)))) ▷ 𝟙 (A ⊗ (C ⊗ B₁))) ⊗≫
          𝟙 (𝟙 (A ⊗ (C ⊗ B₁))) := by
          rw [assocCounit_inv_assocUnit_inv_right A C B₁]
          bicategory
    _ = _ := by
          rw [ex2]
          simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory

end FullTurnNuRVar

end BraidedMonoidalBicategory

end Cattrace
