import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostAssemblyMirror

/-!
# The evaluation link, upper side, part L2°: the link after the braiding (II°) — the content (the mirror of `EvalLinkPost`)

For `lem_three_block_openings_eval_link_upper` (node `lem_three_block_openings_eval_link_upper_post`): the mirror of
`Weak/ThreeBlockOpenings/EvalLinkPost.lean` (rightB, 2026-11-14; the statement `post_link` l. 32 is final) under the dictionary of
CANONICAL_FORMS.md §5 / UPPER_NOTES.md §1 (tensor factors reversed, `a ↔ a•`, `L ↔ R`, `tensorLeftComp ↔ tensorRightComp`, `braidNat f g ↔ braidNat g f`,
every eval_link cell by its `Mirror` name from `EvalLinkCoreMirror`: `postTopMirror`, `postBotMirror`, `closeInterchangeMirror`, `closingCompTop/BotMirror`,
`openRebracketMirror`, `shiftTailBotMirror`, `topTailShiftAfterMirror`, `closingLinkAfterMirror`, `botTailShiftAfterMirror`). On the strand
`(cT° ⊗ U_{R'}) ⊙ E'_R`, the top route's cells after its crossing followed by the skeleton link's cells after the braiding equal `θ° ⊗ U_{R'}`, the split
and the bottom route's cells after its crossing. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast. Statement module by G1 hand ED (text protocol
for G2, 2026-11-15, 58f140e6); PROOFS-ONLY RE-LAND by G4 hand U3 (text protocol for G2, 2026-11-15): the statement lines are byte-identical to ED's,
the proof is the mirror of the lower `post_link`'s (`EvalLinkPost.lean`: the rewrites of the bottom chain `post_bot_cancel … post_bot_eval₃` (et's
`EvalLinkPostBot{,Head,Cancel,Inner,Eval}Mirror`), of the top chain `post_top_k15`, `post_top_inner` (U1's `EvalLinkPostTop{,InnerSteps,Inner}Mirror`),
`post_link_top_n3` and the structural comparison `post_link_structural` (U3's `EvalLinkPostAssemblyMirror`)), so `post_link_mirror` carries `sorryAx`
only through `post_link_assoc_identity_mirror` (the (I')-mirror, node `lem_three_block_openings_eval_link_upper_post_assoc_identity`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- **(II°) The link after the braiding — the content, upper side.** Mirror of `post_link` (`EvalLinkPost.lean` l. 32). On the strand
`(cT° ⊗ U_{R'}) ⊙ E'_R` (`cT° = closingCompTopMirror dS dP`): the top route's cells after its crossing (`postTopMirror`) followed by the skeleton link's
cells after the braiding (`topTailShiftAfterMirror⁻¹`, `closingLinkAfterMirror`, `botTailShiftAfterMirror` under `ρ° ⊗ U_{R'}`,
`ρ° = openRebracketMirror R P P' S S'`) equal `θ° ⊗ U_{R'}` (`map₂ (θ°.hom ×ₘ 𝟙) ▷ E'_R`, `θ° = closeInterchangeMirror dS dP`), the split
`tensorRightComp ρ° cB° U_{R'}⁻¹ ▷ E'_R` and the bottom route's cells after its crossing (`postBotMirror`) under `ρ° ⊗ U_{R'}`.

Proof: the mirror of the lower proof (`EvalLinkPost.lean`, rightB, 2026-11-14), the same nine rewrites and the structural comparison — `post_bot_cancel_mirror`, `post_bot_evaluator_mirror`, `post_bot_inner_mirror`, `post_bot_eval_mirror`, `post_bot_eval₂_mirror`, `post_bot_eval₃_mirror`
(et's bottom chain: the bottom route brought to its evaluation form D8°), `post_top_k15_mirror`, `post_top_inner_mirror` (U1's top chain), `post_link_top_n3_mirror`
(the top route brought to N3° with the tails), then `post_link_structural_mirror` (`EvalLinkPostAssemblyMirror`: the exchanges `post_top_exchanged_mirror`,
`post_bot_exchanged_mirror` of U2 and the associahedron identity (I'°)). The one `sorry` on which it hangs is `post_link_assoc_identity_mirror`
(`EvalLinkAssocIdentityMirror`, node `lem_three_block_openings_eval_link_upper_post_assoc_identity`): `#print axioms` shows `sorryAx` through it alone. -/
theorem post_link_mirror :
    (postTopMirror dR dS dP ⊗≫ (topTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (closingLinkAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ : (closingCompTopMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) =
      (tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ dR.ev ⊗≫
      (tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ▷ dR.ev ⊗≫
      (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ postBotMirror dR dS dP ⊗≫
      𝟙 _ := by
  rw [post_bot_cancel_mirror, post_bot_evaluator_mirror, post_bot_inner_mirror, post_bot_eval_mirror, post_bot_eval₂_mirror, post_bot_eval₃_mirror,
    post_top_k15_mirror, post_top_inner_mirror, post_link_top_n3_mirror]
  exact post_link_structural_mirror dR dS dP

end Cattrace.ShadowDatum
