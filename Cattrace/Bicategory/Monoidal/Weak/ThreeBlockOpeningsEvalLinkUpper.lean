import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkGlueMirror

/-!
# The evaluation link of the canonical upper opening: `evalLevelTopMirror = evalLevelBotMirror ≪≫ whisker (skeletonLinkMirror)⁻¹`

DAG node `lem_three_block_openings_eval_link_upper`, the mirror of `lem_three_block_openings_eval_link` under the dictionary of
`def_shadow_functor_either_side` (CANONICAL_FORMS.md v3.3 §3 row 3 / §5, md5 4836ee43; UPPER_NOTES.md): step S6° of
`lem_shadow_three_block_openings_agree_upper_weak`. The level isomorphisms `evalLevelTopMirror`, `evalLevelBotMirror` of
`def_three_block_canonical_forms_upper` (bc's `UpperLevels`; both re-bound from the stand-ins by 12:3xZ)
differ by `skeletonLinkMirror : closedSkeletonTopMirror ≅ closedSkeletonBotMirror` (`Strands` l. 754) whiskered into the strand slot of
`evalWordBotMirror` (after `R•_I`, `R•_I ⊗ U_I`, `(C'_R ⊗ C'_S) ⊗ C'_P`, the three boxes; before `(E'_S ⊗ E'_P) ⊗ E'_R`, `R_I ⊗ U_I`, `R_I`).
Over `[SymmetricMonoidalBicategoryWeak B]`; every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The mirror strand-skeleton link whiskered into the strand slot: `evalWordBotMirror ≅ evalWordTopMirror` by `skeletonLinkMirror⁻¹`
under the four prefix factors, with the evaluations and the unitors as the suffix. -/
def skeletonLinkMirrorWhisker : evalWordBotMirror dR dS dP M N Q ≅ evalWordTopMirror dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (skeletonLinkMirror R dR.dual P dP.dual S dS.dual).symm _))))

/-- **The closing claim, upper side (the content of step S6°).** `evalCloseTopMirror = evalCloseBotMirror ≪≫ whiskerRightIso skeletonLinkMirror⁻¹
(((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I)`.

Proof: the lower closing claim under the dictionary (tensor factors reversed, `a ↔ a•`, `L ↔ R`, `b_{X,Y} ↔ b_{Y,X}`, every name with the suffix
`Mirror`). Both sides carry the closing words `blockCloseMirror dP R`, `blockCloseMirror dS P` of `closingWordMirror` through `b_{R',−}` and collect
the evaluations: the top order P first (`evalCloseTopMirror_hom`: the P-word split, k14°-k20° as `evalTailUpper dR dP`, `strandShiftSecondMirror`
and `closeOpenMirror dP dS` in `omegaTopTailMirror`, the readback), the bottom order S first (`evalCloseBotMirror_hom`: `slotCloseSplitMirror`,
`slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror`, `evalTailUpper dR dS`, `omegaBotTailMirror`, `botAssemblyMirror⁻¹`). (1) The two
crossings of each order are the pseudonaturality 2-cell of `b` at ONE composite closing 1-cell in two groupings (`braidNat_comp`, `squarePaste`;
the pentagonators and evaluation cells k15°-k20° commuted past the second crossing by `whisker_exchange`). (2) The two groupings differ by the
five-strand associators `openRebracketMirror`, `openTailTopMirror`, `openTailBotMirror` (`fiveStrandMirror`), hence by the pseudonaturality of `b` at
`openRebracketMirror` with `U_{R'}` in the other slot (`braidNat_natural`), conjugated by the two routes' k15°-type pentagonators
`topTailShiftMirror⁻¹`, `botTailShiftMirror`: that is `closingLinkMirror`, so `skeletonLinkMirror = topTailShiftMirror⁻¹ ≪≫ closingLinkMirror ≪≫
botTailShiftMirror` under the evaluation suffix. -/
theorem evalCloseTopMirror_eq_evalCloseBotMirror_skeletonLinkMirror :
    evalCloseTopMirror dR dS dP =
      evalCloseBotMirror dR dS dP ≪≫
        whiskerRightIso (skeletonLinkMirror R dR.dual P dP.dual S dS.dual).symm
          (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) := by
  ext
  rw [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, ← evalCloseTopMirror_hom_skeletonLinkMirror dR dS dP, Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- **The evaluation link, upper side (step S6°).** `evalLevelTopMirror = evalLevelBotMirror ≪≫ whisker (skeletonLinkMirror)⁻¹` as isomorphisms
`W3° ≅ W4°`: the closing claim under the four prefix factors (`evalLevelTopMirror`, `evalLevelBotMirror` are the closing isomorphisms under
`levelPrefixMirror` by definition). -/
theorem evalLevelTopMirror_eq_evalLevelBotMirror_skeletonLinkMirror :
    evalLevelTopMirror dR dS dP M N Q =
      evalLevelBotMirror dR dS dP M N Q ≪≫ skeletonLinkMirrorWhisker dR dS dP M N Q := by
  ext
  simp only [evalLevelTopMirror, evalLevelBotMirror, skeletonLinkMirrorWhisker, evalCloseTopMirror_eq_evalCloseBotMirror_skeletonLinkMirror,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]

/-- The `hom` form: `evalLevelTopMirror.hom ≫ whisker (skeletonLinkMirror).hom = evalLevelBotMirror.hom`. -/
theorem evalLevelTopMirror_hom_skeletonLinkMirror :
    (evalLevelTopMirror dR dS dP M N Q).hom ≫ (skeletonLinkMirrorWhisker dR dS dP M N Q).inv =
      (evalLevelBotMirror dR dS dP M N Q).hom := by
  rw [evalLevelTopMirror_eq_evalLevelBotMirror_skeletonLinkMirror]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Cattrace.ShadowDatum
