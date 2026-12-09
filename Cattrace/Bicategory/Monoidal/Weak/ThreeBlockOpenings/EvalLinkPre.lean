import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells

/-!
# The evaluation link, part L1: the link before the braiding (I)

For `lem_three_block_openings_eval_link` (EVAL_LINK_PLAN.md §5 (I)): `preBot = preTop ≫ (θ ⊗ U_{R'}) ≫ split ≫ rebracketPre⁻¹` — the bottom
route's cells before its crossing (bc's `slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`, et's S1/S2, `χ⁻¹`, `λ`) are the top
route's (the P-word split, `assocInvNat` at the S-word, `χ⁻¹`, `λ`) followed by the `(tensorRight U_{R'})`-image of `closeInterchange` and the prefix
rebracketing. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **(I) The link before the braiding.** The bottom route's cells before its crossing are the top route's followed by `θ ⊗ U_{R'}`
(`closeInterchange`), the split `tensorRightComp ρ cB U_{R'}` and the prefix rebracketing `rebracketPre⁻¹`.

Proof (`EvalLinkPreCells`): both sides are brought to one normal form — the bottom's `slotCloseSplit`, `slotToCarried`, `boxPastClose`,
the merges of `cB`'s letters, and the prefix rebracketing. Bottom (`preBot_normal`): `prefixRegroup_hom`, `k12Gen` against S1
(`k12Gen_hom_comp_cancel`), `χ⁻¹ ; λ` as one `tensorRightComp` (`tensorRightComp_hom_eq_mapComp_inv`). Top (`preTop_link_eq`, `top_normal`):
`preTop_eq`, the naturality of `a•` at the S-word split into `slotCloseSplit`, three `k8Gen⁻¹` and a re-merge (`assocInvNat_bcS_split`), the
re-merge cancelled against θ's first cell (`mergeS_whisker_theta₁`), θ in the slot computed letter by letter as bc's slot cells (`coreSplit_eq`,
`splitCell_theta₁` … `splitCell_thetaEnd`), `rebracketPre⁻¹` as its chain (`rebracketPre_inv_eq`) with the two `tensorRightComp ρ` cells
cancelled. The two normal forms agree by one whisker exchange (the `cB`-merges past the prefix rebracketing) and `pentRev` =
`pentShiftLeft` followed by the counit of `a ⊗ U ⊣ a• ⊗ U` (`pentRev_hom_eq_pentShiftLeft`, by the mates); `normal_eq`. -/
theorem pre_link :
    preBot dR dS dP =
      preTop dR dS dP ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 _ := by
  rw [preBot_normal, preTop_link_eq, top_normal]
  exact normal_eq dR dS dP


end Cattrace.ShadowDatum
