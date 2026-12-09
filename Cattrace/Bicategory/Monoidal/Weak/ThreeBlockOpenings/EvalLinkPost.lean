import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostAssembly

/-!
# The evaluation link, part L2: the link after the braiding (II) — the content

For `lem_three_block_openings_eval_link` (EVAL_LINK_PLAN.md §5 (II), §5c): on the strand `(U_{R'} ⊗ cT) ⊙ E'_R`, the top route's cells after its
crossing followed by the skeleton link's cells after the braiding equal `U_{R'} ⊗ θ`, the split and the bottom route's cells after its crossing.
Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **(II) The link after the braiding — the content.** On the strand `(U_{R'} ⊗ cT) ⊙ E'_R`: the top route's cells after its crossing followed by the
skeleton link's cells after the braiding (`topTailShiftAfter⁻¹`, `closingLinkAfter`, `botTailShiftAfter` under `U_{R'} ⊗ ρ`) equal `U_{R'} ⊗ θ`, the
split `tensorLeftComp`, and the bottom route's cells after its crossing under `U_{R'} ⊗ ρ`.

Proof (to do; EVAL_LINK_PLAN.md §5 (II)): sorting. The S-word `U_{R⊗P'} ⊗ bcS` carried through k15–k20 at P (`postTop`'s Ψ_P) by the cells' naturality in
2-cells; the two k15 transports (`pentagonInvPair_natural₄` along `bcS` for the top, `pentagonInvPair_natural₂` along `bcP` for the bottom — et's bricks);
`closeOpen dP dS` against θ's S-cells and `postBot`'s Ψ_S: the pentagonators at `(R⊗P', P, S', S)`, `(P', P, S', S)`, `(R', R, S', S)` and the unit cells
`rightTwoUnitor` at `(R⊗P', P)`, `(P', P)`, `(R', R)` are related through the evaluations by `pentagonator_naturality`, `rightTwoUnitor_naturality` and the
unit equations of the weak class; what remains is `fiveStrand` (`closingLinkAfter`) and the tensorator merges. -/
theorem post_link :
    (postTop dR dS dP ⊗≫
        (topTailShiftAfter R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        (closingLinkAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ :
      (𝟙 dR.dual ⊗ₘ closingCompTop dS dP) ≫ dR.ev ⟶
        (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
          ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
          assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) =
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ▷ dR.ev ⊗≫
        (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ▷ dR.ev ⊗≫
        (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ postBot dR dS dP ⊗≫ 𝟙 _ := by
  rw [post_bot_cancel, post_bot_evaluator, post_bot_inner, post_bot_eval, post_bot_eval₂, post_bot_eval₃, post_top_k15, post_top_inner,
    post_link_top_n3]
  exact post_link_structural dR dS dP


end Cattrace.ShadowDatum
