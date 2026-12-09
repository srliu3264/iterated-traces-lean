import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsC

/-!
# Part C° of the upper levels proof: the evaluation and assembly levels (`matchCMirror`)

Node `lem_three_block_openings_sort_top_upper_levels` (G2's; text protocol, G3 hand MF): the MIRROR of DS's landed Part C
(`ThreeBlockOpeningsSortTopLevelsC`, md5 29ed5618) under the dictionary of `def_shadow_functor_either_side` (tensor factors reversed,
`L ↔ R`, `a ↔ a•`, cells `k ↔ kMirror`). The last three summands of the left-hand side of the landed `lhs_reorderedMirror_eq_levels`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopUpper`) — the merge of the `P`-closing word at `R` taken inverse (the last
cell of `boxMoveQMirror`, `SortTopUpperLevels.boxMoveQMirror_eq`), `evalTailUpper dR dP` under the six-factor prefix, and
`omegaTopCloseMirror` — equal the two canonical levels `evalLevelTopMirror ≪≫ assemblyTopMirror` of `canonicalOpenMirror`
(`ThreeBlockCanonical.UpperLevels`, `Upper`); its two ends are the boundary cells of the final assembly.

Contents: one generic brick, `Cattrace.MonoidalBicategory.tensorFun_map₂Iso_prod_symm_refl_trans` (the FIRST-slot twin of DS's
`tensorFun_map₂Iso_prod_refl_symm_trans`: the mirror puts `closeRebracketMirror` in the first component of `⊗`), then the core
`evalCloseTopMirror_trans_topAssemblyMirror` (the two regrouping cells of `evalCloseTopMirror` cancel the two cells of `topAssemblyMirror`,
`bicategory` for the re-nesting of the whisker spellings) and `matchCMirror` from it. DS's nested-whisker cancellations
`Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_symm_trans_assoc`, `…_trans_of_eq_refl` are side-free and CITED from the landed
module. Every cell genuine.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A 2-isomorphism `e` in the FIRST slot of the tensor pseudofunctor and its inverse cancel: `⊗.map₂ (e⁻¹ × 1) ≪≫ ⊗.map₂ (e × 1) = refl`
(`Iso.prod` composes componentwise, `Iso.inv_hom_id` in the first component, `map₂_id`). The 0-cells of `B × B` are given explicitly
because `Iso.prod` under `map₂Iso` does not elaborate on its own. The first-slot twin of DS's `tensorFun_map₂Iso_prod_refl_symm_trans`. -/
theorem tensorFun_map₂Iso_prod_symm_refl_trans (X : B) {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) :
    (tensorFun B).map₂Iso (Iso.prod e.symm (Iso.refl (𝟙 X))) ≪≫
        (tensorFun B).map₂Iso (a := (Y, X)) (b := (Z, X)) (Iso.prod e (Iso.refl (𝟙 X))) = Iso.refl _ := by
  ext
  simp [← PrelaxFunctor.map₂_comp, ← prod_id]
  exact (tensorFun B).map₂_id _

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The core of Part C° without the four-factor prefix `p y₁ y₂ z₁`: the evaluation level of the closing word followed by the strand
assembly is the four-cell chain — the two `tensorLeftComp⁻¹` splits, `evalTailUpper dR dP`, `omegaTopTailMirror dR dS dP` — the two
regrouping cells of `evalCloseTopMirror` (`closeRebracketMirror⁻¹`, `tensorRightComp⁻¹`) being cancelled by the two cells of `topAssemblyMirror`. -/
theorem evalCloseTopMirror_trans_topAssemblyMirror :
    evalCloseTopMirror dR dS dP ≪≫
        whiskerRightIso (topAssemblyMirror R dR.dual P dP.dual S dS.dual)
          (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
      whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
              (whiskerRightIso (tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).symm
                (braid dR.dual R ≫ dR.ev)))) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
              (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R)
                (whiskerRightIso (tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).symm
                  (braid dR.dual R ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (omegaTopTailMirror dR dS dP) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [evalCloseTopMirror, topAssemblyMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight]
  -- Step 1 (coherence): the two cells of `topAssemblyMirror` re-nested as `evalCloseTopMirror` nests its two regrouping cells, the glue between gone
  trans ((whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
              (whiskerRightIso (tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).symm
                (braid dR.dual R ≫ dR.ev)))) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
              (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R)
                (whiskerRightIso (tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).symm
                  (braid dR.dual R ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)) ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (omegaTopTailMirror dR dS dP)) ≪⊗≫
      (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
            (whiskerRightIso
              ((tensorFun B).map₂Iso (Iso.prod (closeRebracketMirror P dP.dual S dS.dual).symm (Iso.refl (𝟙 (R ⊗ dR.dual)))))
              (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ≪≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
            (whiskerRightIso
              (tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).symm
              (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ≪≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
            (whiskerRightIso
              (tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual))
              (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ≪≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
            (whiskerRightIso
              ((tensorFun B).map₂Iso (Iso.prod (closeRebracketMirror P dP.dual S dS.dual) (Iso.refl (𝟙 (R ⊗ dR.dual)))))
              (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ≪⊗≫
      Iso.refl _).hom
  · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.comp_id, Category.assoc]
    bicategory
  · -- Step 2: the two pairs cancel (`tensorRightComp` by `Iso.symm_self_id`, the `closeRebracketMirror` cells through the pseudofunctor);
    -- Step 3: the glue is coherence
    rw [Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_symm_trans_assoc,
      Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl _ _ _
        (tensorFun_map₂Iso_prod_symm_refl_trans _ _)]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    bicategory

/-- Part C°: the `P`-closing merge undone, the evaluations `k14°`-`k20°` at the pair `P` and the closing of `S` (`omegaTopCloseMirror`) are the
evaluation level in the top order followed by the assembly level. -/
theorem matchCMirror :
    (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R)) (whiskerRightIso (tensorLeftComp₃ dR.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R)) (braid dR.dual R ≫ dR.ev))))))))).symm ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)))))) ≪⊗≫
    omegaTopCloseMirror dR dS dP M N Q =
      evalLevelTopMirror dR dS dP M N Q ≪≫ assemblyTopMirror dR dS dP M N Q := by
  -- the right-hand side is the core (`evalCloseTopMirror_trans_topAssemblyMirror`) under the four-factor prefix
  have hR : evalLevelTopMirror dR dS dP M N Q ≪≫ assemblyTopMirror dR dS dP M N Q =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (evalCloseTopMirror dR dS dP ≪≫ whiskerRightIso (topAssemblyMirror R dR.dual P dP.dual S dS.dual) _)))) := by
    ext
    simp only [evalLevelTopMirror, assemblyTopMirror, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]
  rw [hR, evalCloseTopMirror_trans_topAssemblyMirror]
  ext
  simp only [omegaTopCloseMirror, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  bicategory

end Cattrace.ShadowDatum
