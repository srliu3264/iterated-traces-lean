import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalfMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTailMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsAssembly

/-!
# Sorting the bottom opening, upper side — the assembly's glue (the proof of `kappaBotMirror_omegaBotMirror_eq_levels` lives in `ThreeBlockOpeningsSortBotUpper`)

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5
aab8048c, §5), of bc's `SortBotLevelsAssembly` (ae233884), generated token for token from the landed text by
`gen/gen_boxes.py` (the generic `whisker_cancel₄` cited from the lower module). The upper levels lemma follows from the three parts with their own
nodes — `nestedCoevLHSMirror_eq` (G1°, `SortBotLevelsCoevEqMirror`), `bottom_eq_cut_qhalf_mirror` (H-B°, `SortBotLevelsBottomCutMirror`),
`boxes_identity_mirror` (H-C°, `SortBotLevelsBoxesMirror`) — and the landed glue (`splitBottomMirror_symm_kappaBotMirror`, `head_flat_hom_extract_mirror`,
`omegaBotOpenMirror_hom`, `tail_hom_mirror`, the bridges of `SortBotLevelsCoevMirror`) and here `evalCloseBotMirror_eq_head` (the canonical
`evalCloseBotMirror` grouped as `evalCloseBotHeadMirror`, then `omegaBotTailMirror`, then `botAssemblyMirror⁻¹`) and `canonicalBotMirror_hom` (the
canonical side flat, `botAssemblyMirror⁻¹ ≫ botAssemblyMirror` cancelled). No `sorry` of its own.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `evalCloseBot_eq_head` (`SortBotLevelsAssembly`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `evalCloseBotMirror` = its head, then `omegaBotTailMirror` under two factors, then `botAssemblyMirror⁻¹` (grouping; the landed text re-associated). -/
theorem evalCloseBotMirror_eq_head :
    evalCloseBotMirror dR dS dP =
      evalCloseBotHeadMirror dR dS dP ≪⊗≫
      whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (omegaBotTailMirror dR dS dP)) ≪⊗≫
      whiskerRightIso (botAssemblyMirror R dR.dual P dP.dual S dS.dual).symm (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [evalCloseBotMirror, evalCloseBotHeadMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.comp_id, Category.assoc]
  bicategory

set_option maxHeartbeats 3200000 in
/-- Mirror of `canonicalBot_hom` (`SortBotLevelsAssembly`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The canonical side, flat: `coevMovePMirror, coevMoveSMirror, boxMoveNMirror, boxMoveQMirror`, `evalCloseBotHeadMirror` under the prefix, `omegaBotTailMirror` under six factors,
`cyclicShiftThreeMirrorFirstIso` under four — `botAssemblyMirror⁻¹ ≪≫ botAssemblyMirror` cancelled (`whisker_cancel₄`). -/
theorem canonicalBotMirror_hom :
    (coevLevelMirror dR dS dP M N Q ≪≫ boxLevelMirror dR dS dP M N Q ≪≫ evalLevelBotMirror dR dS dP M N Q ≪≫ assemblyBotMirror dR dS dP M N Q).hom =
      (dR.coevMovePMirror dS dP M N Q).hom ≫ (dR.coevMoveSMirror dS dP M N Q).hom ≫ (dR.boxMoveNMirror dS dP M N Q).hom ≫ (dR.boxMoveQMirror dS dP M N Q).hom ≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalCloseBotHeadMirror dR dS dP).hom))) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ⊗≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) := by
  simp only [coevLevelMirror, boxLevelMirror, evalLevelBotMirror, assemblyBotMirror, evalCloseBotMirror_eq_head, Iso.trans_hom, bicategoricalIsoComp, bicategoricalComp, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.comp_id, Category.assoc]
  calc _ = (dR.coevMovePMirror dS dP M N Q).hom ≫ (dR.coevMoveSMirror dS dP M N Q).hom ≫ (dR.boxMoveNMirror dS dP M N Q).hom ≫ (dR.boxMoveQMirror dS dP M N Q).hom ≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalCloseBotHeadMirror dR dS dP).hom))) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ⊗≫ (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((botAssemblyMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) ≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((botAssemblyMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))))) ⊗≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) := by
        bicategory
    _ = _ := by
        rw [whisker_cancel₄]
        bicategory

end Cattrace.ShadowDatum
