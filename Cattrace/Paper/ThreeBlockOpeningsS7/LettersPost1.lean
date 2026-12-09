import Cattrace.Paper.ThreeBlockOpeningsS7.SplitsFrames

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.LettersPost1`: letters of atoms whose frame step 1 moved (G2 lead hand a698)

After step 1 of the S7 sorting (`f`, `g` past the wrapped P-slot block; ac25's `s7_exch_L3_L7 … L10`, `…S7.Exchanges`), the atom `L3 = (dR.k10 dP Q).hom`
sits AFTER the slot block, under `lunitInv I ◁ (dP.coev ⊗ₘ F') ◁ …` with `F'` the slot's target word (`a4ed/PHASE_A_LHS.md`, entry `L#7`), where the landed
`s7_letter_L3_frame` (original frame) does not apply. `s7_letter_L3_post1_frame` is the same letter identification `k10 ↦ Σ_{Q, E'_P ⊗ U_{R'}}⁻¹` (`k10_castWord₁`,
re-conjugated by `s7_reconj_assocInv`, flattened by `s7_pushRR`/`s7_pushR₁`) in that frame (PLAN.md §10 ARB2.5). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `L3 = (dR.k10 dP Q).hom` after step 1 (frame `L#7` of `PHASE_A_LHS.md`) is the letter `Σ_{Q, E'_P ⊗ U_{R'}}⁻¹` under
`… ◁ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ assoc P (dP.dual ⊗ P) dR.dual ◁ (− ▷ (assocInv R (unitObj B) dR.dual ≫ …))`. -/
theorem s7_letter_L3_post1_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (dP.coev ⊗ₘ lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
          assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (P ⊗ dP.dual) P dR.dual ◁
            (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁
              (dR.k10 dP Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (lunitInv (unitObj B) ◁
        (dP.coev ⊗ₘ lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
          assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (P ⊗ dP.dual) P dR.dual ◁ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ assoc P (dP.dual ⊗ P) dR.dual ◁
          ((interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
            (assocInv R (unitObj B) dR.dual ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := by
  have h₁ : CastWord₁ (dR.k10 dP Q).hom
      ((assoc P (dP.dual ⊗ P) dR.dual ◁ (interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv) ▷ assocInv R (unitObj B) dR.dual) :=
    (s7_reconj_assocInv _).trans (((k10_castWord₁ dR dP Q).whiskerLeft _).whiskerRight _)
  have h₂ : CastWord₁ ((dR.k10 dP Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (assoc P (dP.dual ⊗ P) dR.dual ◁ ((interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
        (assocInv R (unitObj B) dR.dual ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) :=
    (h₁.whiskerRight _).trans ((s7_pushRR _ _ _).trans (s7_pushR₁ _ _ _))
  exact (((h₂.whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

end Left

end ShadowDatum

end Cattrace
