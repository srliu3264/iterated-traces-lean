import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCellsMirror

/-!
# The evaluation link, part L1: the link before the braiding (I)

For `lem_three_block_openings_eval_link` (EVAL_LINK_PLAN.md §5 (I)): `preBotMirror = preTopMirror ≫ (θ ⊗ U_{R'}) ≫ split ≫ rebracketPreMirror⁻¹` — the bottom
route's cells before its crossing (bc's `slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror`, et's S1/S2, `χ⁻¹`, `λ`) are the top
route's (the P-word split, `assocNat` at the S-word, `χ⁻¹`, `λ`) followed by the `(tensorLeft U_{R'})`-image of `closeInterchangeMirror` and the prefix
rebracketing. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- **(I) The link before the braiding.** The bottom route's cells before its crossing are the top route's followed by `θ ⊗ U_{R'}`
(`closeInterchangeMirror`), the split `tensorLeftComp ρ cB U_{R'}` and the prefix rebracketing `rebracketPreMirror⁻¹`.

Proof (`EvalLinkPreCells`): both sides are brought to one normal form — the bottom's `slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`,
the merges of `cB`'s letters, and the prefix rebracketing. Bottom (`preBot_normal_mirror`): `prefixRegroup_hom`, `k12MirrorGen` against S1
(`k12Gen_hom_comp_cancel_mirror`), `χ⁻¹ ; λ` as one `tensorLeftComp` (`tensorRightComp_hom_eq_mapComp_inv_mirror`). Top (`preTop_link_eq_mirror`, `top_normal_mirror`):
`preTop_eq_mirror`, the naturality of `a•` at the S-word split into `slotCloseSplitMirror`, three `k8MirrorGen⁻¹` and a re-merge (`assocInvNat_bcS_split_mirror`), the
re-merge cancelled against θ's first cell (`mergeS_whisker_theta₁_mirror`), θ in the slot computed letter by letter as bc's slot cells (`coreSplit_eq_mirror`,
`splitCell_theta₁_mirror` … `splitCell_thetaEnd_mirror`), `rebracketPreMirror⁻¹` as its chain (`rebracketPre_inv_eq_mirror`) with the two `tensorLeftComp ρ` cells
cancelled. The two normal forms agree by one whisker exchange (the `cB`-merges past the prefix rebracketing) and `pentagonator` =
`pentShiftRight` followed by the counit of `a ⊗ U ⊣ a• ⊗ U` (`pentRev_hom_eq_pentShiftLeft_mirror`, by the mates); `normal_eq_mirror`. -/
theorem pre_link_mirror :
    preBotMirror dR dS dP =
      preTopMirror dR dS dP ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 _ := by
  rw [preBot_normal_mirror, preTop_link_eq_mirror, top_normal_mirror]
  exact normal_eq_mirror dR dS dP


end Cattrace.ShadowDatum
